/* Test init for a disposable two-CPU QEMU guest. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <sched.h>
#include <signal.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/inotify.h>
#include <sys/mount.h>
#include <sys/prctl.h>
#include <sys/reboot.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define TRACE "/sys/kernel/tracing/"

static volatile sig_atomic_t signals;

static void finish(void)
{
	fflush(NULL);
	reboot(RB_POWER_OFF);
	for (;;)
		pause();
}

static void die(const char *operation)
{
	perror(operation);
	printf("SSSW_LAB FAIL %s\n", operation);
	if (getpid() == 1)
		finish();
	_exit(2);
}

static void config(const char *leaf, const char *value)
{
	char path[256];
	int fd;

	snprintf(path, sizeof(path), TRACE "%s", leaf);
	fd = open(path, O_WRONLY | O_TRUNC);
	if (fd < 0 || write(fd, value, strlen(value)) != (ssize_t)strlen(value))
		die(path);
	close(fd);
}

static void event(const char *name, const char *filter)
{
	char path[128];

	snprintf(path, sizeof(path), "events/%s/filter", name);
	config(path, filter);
	snprintf(path, sizeof(path), "events/%s/enable", name);
	config(path, "1\n");
}

static void pin(unsigned int cpu)
{
	cpu_set_t mask;

	CPU_ZERO(&mask);
	CPU_SET(cpu, &mask);
	if (sched_setaffinity(0, sizeof(mask), &mask))
		die("sched_setaffinity");
}

static void token(int fd)
{
	if (write(fd, "x", 1) != 1)
		die("write pipe");
}

static void await(int fd)
{
	char byte;

	if (read(fd, &byte, 1) != 1)
		die("read pipe");
}

static void caught(int sig)
{
	(void)sig;
	signals++;
}

static void reader(int go, int inotify)
{
	struct sigaction action = { .sa_handler = caught };
	char buffer[4096];
	ssize_t result;
	int saved_errno;

	pin(0);
	if (sigemptyset(&action.sa_mask) || sigaction(SIGUSR1, &action, NULL))
		die("sigaction");
	await(go);
	if (prctl(PR_SET_NAME, "sssw-lab-warm", 0, 0, 0))
		die("name warmup reader");
	if (read(inotify, buffer, sizeof(buffer)) <= 0)
		die("inotify warmup");
	if (prctl(PR_SET_NAME, "sssw-lab-read", 0, 0, 0))
		die("name measured reader");
	errno = 0;
	result = read(inotify, buffer, sizeof(buffer));
	saved_errno = errno;
	printf("SSSW_LAB READER ret=%zd errno=%d signals=%d\n",
	       result, saved_errno, signals);
	_exit(result == -1 && saved_errno == EINTR && signals == 1 ? 0 : 3);
}

static void competitor(int trigger)
{
	pin(0);
	if (prctl(PR_SET_NAME, "sssw-lab-peer", 0, 0, 0) ||
	    setpriority(PRIO_PROCESS, 0, -10))
		die("set competitor priority");
	await(trigger);
	_exit(0);
}

static long seconds(void)
{
	struct timespec now;

	if (clock_gettime(CLOCK_MONOTONIC, &now))
		die("clock_gettime");
	return now.tv_sec;
}

static void trace_stats(unsigned int cpu)
{
	char path[96], buffer[4096];
	ssize_t n;
	int fd;

	snprintf(path, sizeof(path), TRACE "per_cpu/cpu%u/stats", cpu);
	fd = open(path, O_RDONLY);
	if (fd < 0)
		die(path);
	n = read(fd, buffer, sizeof(buffer) - 1);
	if (n < 0)
		die(path);
	buffer[n] = 0;
	printf("SSSW_LAB STATS cpu=%u\n%s", cpu, buffer);
	close(fd);
}

static void trial(unsigned int number)
{
	int go[2], trigger[2], inotify, trace, status = -1, peer_status = -1;
	pid_t target, peer;
	char filter[128], stream[8192], attempt[64];
	size_t kept = 0;
	bool warmed = false, sent = false, exited = false;
	long deadline;

	inotify = inotify_init1(0);
	if (inotify < 0 || inotify_add_watch(inotify, "/watched", IN_CREATE) < 0)
		die("inotify setup");
	if (pipe(go) || pipe(trigger))
		die("pipe");
	peer = fork();
	if (peer < 0)
		die("fork competitor");
	if (!peer) {
		close(trigger[1]);
		competitor(trigger[0]);
	}
	target = fork();
	if (target < 0)
		die("fork reader");
	if (!target)
		reader(go[0], inotify);

	config("tracing_on", "0\n");
	config("trace", "\n");
	snprintf(filter, sizeof(filter), "prev_pid == %d || next_pid == %d\n", target, target);
	event("sched/sched_switch", filter);
	snprintf(filter, sizeof(filter), "pid == %d\n", target);
	event("sched/sched_wakeup", filter);
	event("signal/signal_generate", filter);
	snprintf(filter, sizeof(filter), "common_pid == %d\n", target);
	event("signal/signal_deliver", filter);
	snprintf(filter, sizeof(filter), "id == %d\n", target);
	event("rv/event_sssw", filter);
	event("rv/error_sssw", filter);
	config("rv/enabled_monitors", "sssw\n");
	config("rv/monitoring_on", "1\n");
	config("tracing_on", "1\n");
	trace = open(TRACE "trace_pipe", O_RDONLY | O_NONBLOCK);
	if (trace < 0)
		die("open trace_pipe");
	printf("SSSW_LAB BEGIN trial=%u tid=%d\n", number, target);
	snprintf(attempt, sizeof(attempt), "SSSW_LAB ATTEMPT tid=%d ", target);
	token(go[1]);
	deadline = seconds() + 10;
	while (seconds() < deadline) {
		struct pollfd poller = { .fd = trace, .events = POLLIN };
		char *line, *end;
		ssize_t got;
		int ready = poll(&poller, 1, 100);

		if (ready < 0 && errno != EINTR)
			die("poll trace_pipe");
		got = ready > 0 ? read(trace, stream + kept, sizeof(stream) - kept - 1) : 0;
		if (got < 0 && errno != EAGAIN && errno != EINTR)
			die("read trace_pipe");
		if (got > 0) {
			kept += got;
			stream[kept] = 0;
			line = stream;
			while ((end = strchr(line, '\n'))) {
				*end = 0;
				puts(line);
				if (!warmed && strstr(line, "prev_comm=sssw-lab-warm") &&
				    strstr(line, "prev_state=S ")) {
					int fd = open("/watched/tick", O_CREAT | O_EXCL | O_WRONLY, 0600);

					if (fd < 0)
						die("create warmup event");
					close(fd);
					warmed = true;
				}
				if (!sent && strstr(line, attempt)) {
					token(trigger[1]);
					if (syscall(SYS_tgkill, target, target, SIGUSR1))
						die("send signal");
					sent = true;
				}
				line = end + 1;
			}
			kept -= line - stream;
			memmove(stream, line, kept);
			if (kept == sizeof(stream) - 1)
				die("trace line too long");
		}
		if (!exited && waitpid(target, &status, WNOHANG) == target)
			exited = true;
		if (exited && !ready)
			break;
	}
	config("tracing_on", "0\n");
	trace_stats(0);
	trace_stats(1);
	config("rv/enabled_monitors", "!sssw\n");
	if (!sent)
		token(trigger[1]);
	waitpid(peer, &peer_status, 0);
	if (!exited) {
		kill(target, SIGKILL);
		waitpid(target, &status, 0);
	}
	printf("SSSW_LAB END trial=%u warm=%d sent=%d reader_status=%d peer_status=%d\n",
	       number, warmed, sent, status, peer_status);
	close(trace);
	close(inotify);
	close(go[0]);
	close(go[1]);
	close(trigger[0]);
	close(trigger[1]);
	unlink("/watched/tick");
}

int main(void)
{
	char cmdline[4096], *argument;
	unsigned int count = 1;
	int fd;
	ssize_t n;

	setvbuf(stdout, NULL, _IOLBF, 0);
	if (mount("proc", "/proc", "proc", 0, NULL) ||
	    mount("sysfs", "/sys", "sysfs", 0, NULL) ||
	    mount("tracefs", "/sys/kernel/tracing", "tracefs", 0, NULL) ||
	    mkdir("/watched", 0700))
		die("mount guest filesystems");
	fd = open("/proc/cmdline", O_RDONLY);
	if (fd < 0)
		die("open cmdline");
	n = read(fd, cmdline, sizeof(cmdline) - 1);
	if (n < 0)
		die("read cmdline");
	cmdline[n] = 0;
	close(fd);
	argument = strstr(cmdline, "sssw_lab_trials=");
	if (argument)
		count = strtoul(argument + strlen("sssw_lab_trials="), NULL, 10);
	if (!count || count > 100)
		die("invalid trial count");
	config("trace_clock", "global\n");
	config("buffer_size_kb", "256\n");
	pin(1);
	for (unsigned int i = 1; i <= count; i++)
		trial(i);
	finish();
}

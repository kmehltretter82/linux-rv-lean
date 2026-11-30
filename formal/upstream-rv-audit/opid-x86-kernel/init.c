/* Minimal freestanding x86_64 init for live opid non-RT self-wakeup reproduction.
 *
 * Uses only standard AF_UNIX SOCK_STREAM + SO_RCVTIMEO = 1us (1 jiffy) so
 * unix_stream_data_wait() calls schedule_timeout(1) on an unmodified kernel.
 * On non-RT (!force_irqthreads), an inline TIMER_SOFTIRQ tick between
 * add_timer() and schedule() runs process_timeout() -> wake_up_process(current)
 * with IRQs enabled, hitting try_to_wake_up()'s lockless p == current path and
 * firing trace_sched_waking() with irqs_disabled() == 0 -> error_opid.
 */
#include <stddef.h>

#define SYS_read        0
#define SYS_write       1
#define SYS_open        2
#define SYS_close       3
#define SYS_nanosleep   35
#define SYS_socketpair  53
#define SYS_setsockopt  54
#define SYS_fork        57
#define SYS_wait4       61
#define SYS_kill        62
#define SYS_prctl       157
#define SYS_mount       165
#define SYS_reboot      169
#define SYS_sched_setaffinity 203
#define SYS_exit_group  231

#define O_RDONLY 0
#define O_WRONLY 1
#define O_TRUNC  01000
#define PR_SET_NAME 15

#define AF_UNIX      1
#define SOCK_STREAM  1
#define SOL_SOCKET   1
#define SO_RCVTIMEO  20
#define SIGKILL      9

#define LINUX_REBOOT_MAGIC1 0xfee1dead
#define LINUX_REBOOT_MAGIC2 672274793
#define LINUX_REBOOT_CMD_RESTART 0x01234567
#define LINUX_REBOOT_CMD_POWER_OFF 0x4321fedc

struct timeval {
	long tv_sec;
	long tv_usec;
};

struct timespec {
	long tv_sec;
	long tv_nsec;
};

static long sc6(long n, long a1, long a2, long a3, long a4, long a5, long a6)
{
	long ret;
	register long r10 __asm__("r10") = a4;
	register long r8 __asm__("r8") = a5;
	register long r9 __asm__("r9") = a6;
	__asm__ volatile("syscall"
			 : "=a"(ret)
			 : "a"(n), "D"(a1), "S"(a2), "d"(a3), "r"(r10), "r"(r8), "r"(r9)
			 : "rcx", "r11", "memory");
	return ret;
}

static size_t slen(const char *s)
{
	size_t n = 0;
	while (s[n])
		n++;
	return n;
}

static void puts_raw(const char *s)
{
	sc6(SYS_write, 1, (long)s, (long)slen(s), 0, 0, 0);
}

static void put_num(long v)
{
	char buf[32];
	int i = 0;
	if (v < 0) {
		puts_raw("-");
		v = -v;
	}
	if (v == 0) {
		puts_raw("0");
		return;
	}
	while (v > 0 && i < 30) {
		buf[i++] = '0' + (v % 10);
		v /= 10;
	}
	while (i > 0) {
		char c = buf[--i];
		sc6(SYS_write, 1, (long)&c, 1, 0, 0, 0);
	}
}

static void poweroff(void)
{
	sc6(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2,
	    LINUX_REBOOT_CMD_POWER_OFF, 0, 0, 0);
	sc6(SYS_reboot, LINUX_REBOOT_MAGIC1, LINUX_REBOOT_MAGIC2,
	    LINUX_REBOOT_CMD_RESTART, 0, 0, 0);
	for (;;)
		sc6(SYS_exit_group, 0, 0, 0, 0, 0, 0);
}

static void write_file(const char *path, const char *val, int required)
{
	long fd = sc6(SYS_open, (long)path, O_WRONLY | O_TRUNC, 0, 0, 0, 0);
	if (fd < 0) {
		if (required) {
			puts_raw("OPID_LAB FAIL open ");
			puts_raw(path);
			puts_raw("\n");
			poweroff();
		}
		return;
	}
	long wr = sc6(SYS_write, fd, (long)val, (long)slen(val), 0, 0, 0);
	sc6(SYS_close, fd, 0, 0, 0, 0, 0);
	if (wr < 0 && required) {
		puts_raw("OPID_LAB FAIL write ");
		puts_raw(path);
		puts_raw(" err=");
		put_num(wr);
		puts_raw("\n");
		poweroff();
	}
}

static int read_first_char(const char *path)
{
	char c = 0;
	long fd = sc6(SYS_open, (long)path, O_RDONLY, 0, 0, 0, 0);
	if (fd < 0)
		return -1;
	long n = sc6(SYS_read, fd, (long)&c, 1, 0, 0, 0);
	sc6(SYS_close, fd, 0, 0, 0, 0, 0);
	return n > 0 ? (unsigned char)c : -1;
}

static void dump_tail_of_trace(void)
{
	/* Keep a 128 KiB ring window of the end of trace so serial output shows the
	 * full causal chain from timer_start + softirq_entry through error_env_opid. */
	static char ring[131072];
	static char tmp[4096];
	size_t total = 0;
	long fd = sc6(SYS_open, (long)"/sys/kernel/tracing/trace", O_RDONLY, 0, 0, 0, 0);
	if (fd < 0) {
		puts_raw("OPID_LAB FAIL dump\n");
		return;
	}
	for (;;) {
		long n = sc6(SYS_read, fd, (long)tmp, sizeof(tmp), 0, 0, 0);
		if (n <= 0)
			break;
		for (long i = 0; i < n; i++) {
			ring[total % sizeof(ring)] = tmp[i];
			total++;
		}
	}
	sc6(SYS_close, fd, 0, 0, 0, 0, 0);
	if (total <= sizeof(ring)) {
		sc6(SYS_write, 1, (long)ring, (long)total, 0, 0, 0);
	} else {
		size_t start = total % sizeof(ring);
		sc6(SYS_write, 1, (long)(ring + start), (long)(sizeof(ring) - start), 0, 0, 0);
		sc6(SYS_write, 1, (long)ring, (long)start, 0, 0, 0);
	}
}

static void worker_loop(int is_packer)
{
	int sv[2];
	char buf[1];
	/* Packers use 520ms (level-2 timer-wheel bucket, 64-jiffy granularity) so all
	 * packers coalesce into a single TIMER_SOFTIRQ burst > 3 jiffies long.
	 * Victims use 1us (1 jiffy, level-0 bucket_expiry = jiffies + 2) so when the
	 * packer burst runs inline on a victim between add_timer() and schedule(),
	 * __run_timers() advances into the victim's own bucket and calls
	 * process_timeout(current) with IRQs enabled. */
	struct timeval tv = { .tv_sec = 0, .tv_usec = is_packer ? 520000 : 1 };
	unsigned long cpu0_mask = 1UL;

	/* Pin workers to CPU 0 so packers and victims share one per-CPU timer base
	 * even on multi-vCPU SMP guests. */
	sc6(SYS_sched_setaffinity, 0, sizeof(cpu0_mask), (long)&cpu0_mask, 0, 0, 0);
	sc6(SYS_prctl, PR_SET_NAME, (long)(is_packer ? "opid-packer" : "opid-victim"), 0, 0, 0, 0);
	if (sc6(SYS_socketpair, AF_UNIX, SOCK_STREAM, 0, (long)sv, 0, 0) < 0)
		sc6(SYS_exit_group, 1, 0, 0, 0, 0, 0);
	if (sc6(SYS_setsockopt, sv[0], SOL_SOCKET, SO_RCVTIMEO, (long)&tv, sizeof(tv), 0) < 0)
		sc6(SYS_exit_group, 2, 0, 0, 0, 0, 0);

	for (int i = 0; i < 30000; i++) {
		sc6(SYS_read, sv[0], (long)buf, 1, 0, 0, 0);
		if ((i & 7) == 0 && read_first_char("/sys/kernel/tracing/tracing_on") == '0')
			break;
	}
	sc6(SYS_exit_group, 0, 0, 0, 0, 0, 0);
}

void _start(void)
{
	long pids[380];
	int npackers = 320;
	int nvictims = 60;
	int nworkers = npackers + nvictims;
	struct timespec poll_ts = { .tv_sec = 0, .tv_nsec = 100000000L }; /* 100 ms */
	int triggered = 0;

	if (sc6(SYS_mount, (long)"proc", (long)"/proc", (long)"proc", 0, 0, 0) < 0 ||
	    sc6(SYS_mount, (long)"sysfs", (long)"/sys", (long)"sysfs", 0, 0, 0) < 0 ||
	    sc6(SYS_mount, (long)"tracefs", (long)"/sys/kernel/tracing", (long)"tracefs", 0, 0, 0) < 0) {
		puts_raw("OPID_LAB FAIL mount\n");
		poweroff();
	}

	write_file("/sys/kernel/tracing/tracing_on", "0\n", 1);
	write_file("/sys/kernel/tracing/trace", "\n", 1);
	write_file("/sys/kernel/tracing/trace_clock", "global\n", 1);
	write_file("/sys/kernel/tracing/buffer_size_kb", "512\n", 1);
	write_file("/sys/kernel/tracing/events/rv/event_opid/enable", "1\n", 0);
	write_file("/sys/kernel/tracing/events/rv/error_opid/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/rv/error_env_opid/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/sched/sched_waking/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/sched/sched_wakeup/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/sched/sched_switch/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/timer/timer_start/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/timer/timer_expire_entry/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/timer/timer_expire_exit/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/irq/softirq_entry/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/irq/softirq_exit/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/rv/error_opid/trigger", "traceoff\n", 0);
	write_file("/sys/kernel/tracing/events/rv/error_env_opid/trigger", "traceoff\n", 1);
#ifdef OPID_STOP_ON_ACCEPT
	/* Candidate kernel only: stop at the first accepted self-wakeup with IRQs
	 * enabled. Bit 0 of common_flags is TRACE_FLAG_IRQS_OFF. */
	write_file("/sys/kernel/tracing/events/rv/event_opid/trigger",
		   "traceoff if event == \"sched_waking_current\" && !(common_flags & 1)\n", 1);
#endif

	write_file("/sys/kernel/tracing/rv/monitors/sched/opid/reactors", "printk\n", 1);
	write_file("/sys/kernel/tracing/rv/enabled_monitors", "sched:opid\n", 1);
	write_file("/sys/kernel/tracing/rv/monitoring_on", "1\n", 1);
	write_file("/sys/kernel/tracing/tracing_on", "1\n", 1);

	puts_raw("OPID_LAB BEGIN\n");
	for (int i = 0; i < nworkers; i++) {
		long p = sc6(SYS_fork, 0, 0, 0, 0, 0, 0);
		if (p == 0)
			worker_loop(i < npackers);
		pids[i] = p;
	}

	/* Poll up to 10 seconds for traceoff (triggered by error_env_opid). */
	for (int tick = 0; tick < 100; tick++) {
		sc6(SYS_nanosleep, (long)&poll_ts, 0, 0, 0, 0, 0);
		if (read_first_char("/sys/kernel/tracing/tracing_on") == '0') {
			triggered = 1;
			puts_raw("OPID_LAB TRIGGERED tick=");
			put_num(tick);
			puts_raw("\n");
			break;
		}
	}

	write_file("/sys/kernel/tracing/tracing_on", "0\n", 1);
	for (int i = 0; i < nworkers; i++) {
		if (pids[i] > 0)
			sc6(SYS_kill, pids[i], SIGKILL, 0, 0, 0, 0);
	}
	for (int i = 0; i < nworkers; i++) {
		if (pids[i] > 0)
			sc6(SYS_wait4, pids[i], 0, 0, 0, 0, 0);
	}

	write_file("/sys/kernel/tracing/rv/enabled_monitors", "!sched:opid\n", 1);
	puts_raw("OPID_LAB DONE triggered=");
	put_num(triggered);
	puts_raw("\n");
	puts_raw("OPID_LAB TRACE_START\n");
	dump_tail_of_trace();
	puts_raw("\nOPID_LAB TRACE_END\n");
	poweroff();
}

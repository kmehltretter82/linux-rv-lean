/* Minimal freestanding x86_64 init for live sts system-vector reproduction. */
#include <stddef.h>

#define SYS_read        0
#define SYS_write       1
#define SYS_open        2
#define SYS_close       3
#define SYS_nanosleep   35
#define SYS_prctl       157
#define SYS_mount       165
#define SYS_reboot      169
#define SYS_exit_group  231

#define O_RDONLY 0
#define O_WRONLY 1
#define O_TRUNC  01000
#define PR_SET_NAME 15

#define LINUX_REBOOT_MAGIC1 0xfee1dead
#define LINUX_REBOOT_MAGIC2 672274793
#define LINUX_REBOOT_CMD_RESTART 0x01234567
#define LINUX_REBOOT_CMD_POWER_OFF 0x4321fedc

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
			puts_raw("STS_LAB FAIL open ");
			puts_raw(path);
			puts_raw("\n");
			poweroff();
		}
		return;
	}
	sc6(SYS_write, fd, (long)val, (long)slen(val), 0, 0, 0);
	sc6(SYS_close, fd, 0, 0, 0, 0, 0);
}

static void dump_file(const char *path)
{
	static char buf[4096];
	long fd = sc6(SYS_open, (long)path, O_RDONLY, 0, 0, 0, 0);
	long n;
	if (fd < 0) {
		puts_raw("STS_LAB FAIL dump\n");
		return;
	}
	while ((n = sc6(SYS_read, fd, (long)buf, sizeof(buf), 0, 0, 0)) > 0)
		sc6(SYS_write, 1, (long)buf, n, 0, 0, 0);
	sc6(SYS_close, fd, 0, 0, 0, 0, 0);
}

void _start(void)
{
	struct timespec ts = { .tv_sec = 0, .tv_nsec = 20000000L };

	if (sc6(SYS_mount, (long)"proc", (long)"/proc", (long)"proc", 0, 0, 0) < 0 ||
	    sc6(SYS_mount, (long)"sysfs", (long)"/sys", (long)"sysfs", 0, 0, 0) < 0 ||
	    sc6(SYS_mount, (long)"tracefs", (long)"/sys/kernel/tracing", (long)"tracefs", 0, 0, 0) < 0) {
		puts_raw("STS_LAB FAIL mount\n");
		poweroff();
	}

	write_file("/sys/kernel/tracing/tracing_on", "0\n", 1);
	write_file("/sys/kernel/tracing/trace", "\n", 1);
	write_file("/sys/kernel/tracing/trace_clock", "global\n", 1);
	write_file("/sys/kernel/tracing/buffer_size_kb", "512\n", 1);
	write_file("/sys/kernel/tracing/events/rv/event_sts/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/rv/error_sts/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/sched/sched_switch/enable", "1\n", 1);
	write_file("/sys/kernel/tracing/events/irq_vectors/x86_platform_ipi_entry/enable", "1\n", 0);
	write_file("/sys/kernel/tracing/events/irq_vectors/spurious_apic_entry/enable", "1\n", 0);
	write_file("/sys/kernel/tracing/events/irq_vectors/error_apic_entry/enable", "1\n", 0);
	write_file("/sys/kernel/tracing/events/irq_vectors/reschedule_entry/enable", "1\n", 0);

	write_file("/sys/kernel/tracing/rv/enabled_monitors", "sts\n", 1);
	write_file("/sys/kernel/tracing/rv/monitoring_on", "1\n", 1);
	write_file("/sys/kernel/tracing/tracing_on", "1\n", 1);

	puts_raw("STS_LAB BEGIN\n");
	/* Warm up sts synchronization before naming ourselves sts-lab-run */
	sc6(SYS_nanosleep, (long)&ts, 0, 0, 0, 0, 0);
	sc6(SYS_prctl, PR_SET_NAME, (long)"sts-lab-run", 0, 0, 0, 0);
	for (int i = 0; i < 4; i++)
		sc6(SYS_nanosleep, (long)&ts, 0, 0, 0, 0, 0);
	sc6(SYS_prctl, PR_SET_NAME, (long)"sts-lab-done", 0, 0, 0, 0);

	write_file("/sys/kernel/tracing/tracing_on", "0\n", 1);
	write_file("/sys/kernel/tracing/rv/enabled_monitors", "!sts\n", 1);
	puts_raw("STS_LAB TRACE_START\n");
	dump_file("/sys/kernel/tracing/trace");
	puts_raw("STS_LAB TRACE_END\n");
	poweroff();
}

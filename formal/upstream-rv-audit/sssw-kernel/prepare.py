"""Apply the test-only instrumentation to a disposable v7.4-rc2 source export."""

import argparse
from pathlib import Path


def replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"Unexpected source at {path}: {old!r}")
    path.write_text(text.replace(old, new))


GATE = r'''
static bool sssw_lab_gate_enabled;

static int __init sssw_lab_gate_arg(char *value)
{
	return !kstrtobool(value, &sssw_lab_gate_enabled);
}
__setup("sssw_lab_gate=", sssw_lab_gate_arg);

static void sssw_lab_probe(void *data, struct task_struct *task, int state)
{
	if (!strncmp(task->comm, "sssw-lab-", 9))
		trace_printk("SSSW_LAB STATE tid=%d state=%d\n", task_pid_nr(task), state);
}

static int __init sssw_lab_init(void)
{
	return tracepoint_probe_register(&__tracepoint_sched_set_state_tp,
					 (void *)sssw_lab_probe, NULL);
}
late_initcall(sssw_lab_init);

static void sssw_lab_gate(void)
{
	unsigned long deadline;

	if (strcmp(current->comm, "sssw-lab-read"))
		return;
	if (sssw_lab_gate_enabled)
		preempt_disable();
	trace_printk("SSSW_LAB ATTEMPT tid=%d pending=%d\n",
		     task_pid_nr(current), signal_pending(current));
	if (!sssw_lab_gate_enabled)
		return;

	deadline = jiffies + 2 * HZ;
	while (!signal_pending(current) && time_before(jiffies, deadline))
		cpu_relax();
	trace_printk("SSSW_LAB RELEASE tid=%d pending=%d\n",
		     task_pid_nr(current), signal_pending(current));
	preempt_enable_no_resched();
}
'''

KUNIT = r'''
static void rv_test_sssw_wait_completion(struct kunit *test)
{
	struct task_struct *target = rv_kunit_alloc_mock_task(test);
	struct task_struct *other = rv_kunit_alloc_mock_task(test);
	struct rv_kunit_ctx *ctx = test->priv;

	prepare_test(test, &rv_sssw_ops.mon);
	rv_sssw_ops.handle_sched_set_state(NULL, target, TASK_RUNNING);
	rv_sssw_ops.handle_sched_set_state(NULL, target, TASK_INTERRUPTIBLE);
	rv_sssw_ops.handle_sched_switch(NULL, false, target, other, TASK_RUNNING);
	rv_sssw_ops.handle_sched_switch(NULL, false, other, target, TASK_RUNNING);
	KUNIT_ASSERT_EQ(test, ctx->reactions, 0);

	rv_sssw_ops.handle_sched_set_state(NULL, target, TASK_RUNNING);
	KUNIT_ASSERT_EQ_MSG(test, ctx->reactions, 0,
			    "runnable update must preserve signal_wakeup");

	/* Runnable would accept this switch. Signal_wakeup rejects it. */
	RV_KUNIT_EXPECT_REACTION_HERE(test, ctx)
		rv_sssw_ops.handle_sched_switch(NULL, false, target, other, TASK_RTLOCK_WAIT);
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    src = args.source
    inotify = src / "fs/notify/inotify/inotify_user.c"
    replace(inotify, "#include <linux/inotify.h>", "#include <linux/inotify.h>\n"
            "#include <linux/jiffies.h>\n#include <linux/tracepoint.h>")
    anchor = "static int inotify_max_queued_events __read_mostly;"
    replace(inotify, anchor, GATE + "\n" + anchor)
    anchor = "\t\twait_woken(&wait, TASK_INTERRUPTIBLE, MAX_SCHEDULE_TIMEOUT);"
    replace(inotify, anchor, "\t\tsssw_lab_gate();\n" + anchor)

    rv = src / "kernel/trace/rv"
    test = rv / "monitors/sssw/sssw_kunit.c"
    replace(test, "\n#else\n", KUNIT + "\n#else\n")
    anchor = "#define rv_test_sssw rv_test_stub"
    replace(test, anchor, anchor + "\n#define rv_test_sssw_wait_completion rv_test_stub")
    replace(rv / "rv_monitors_test.c", "\tKUNIT_CASE(rv_test_sssw),",
            "\tKUNIT_CASE(rv_test_sssw),\n\tKUNIT_CASE(rv_test_sssw_wait_completion),")


if __name__ == "__main__":
    main()

"""Apply test-only x86_64 sts self-IPI gate (and optional candidate probe fix) to v7.4-rc2."""

import argparse
from pathlib import Path


def replace(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"Unexpected source at {path}: {old!r}")
    path.write_text(text.replace(old, new))


GATE = r'''
#ifdef CONFIG_X86_LOCAL_APIC
#include <linux/delay.h>
#include <asm/apic.h>

static int sts_lab_vector;
static atomic_t sts_lab_budget = ATOMIC_INIT(0);

static int __init sts_lab_vector_arg(char *value)
{
	return !kstrtoint(value, 0, &sts_lab_vector);
}
__setup("sts_lab_vector=", sts_lab_vector_arg);

static int __init sts_lab_budget_arg(char *value)
{
	int v = 0;

	if (kstrtoint(value, 0, &v) || v < 0)
		return 0;
	atomic_set(&sts_lab_budget, v);
	return 1;
}
__setup("sts_lab_budget=", sts_lab_budget_arg);

static void sts_lab_gate(void)
{
	if (!sts_lab_vector || strcmp(current->comm, "sts-lab-run"))
		return;
	if (atomic_dec_if_positive(&sts_lab_budget) < 0)
		return;
	trace_printk("STS_LAB FIRE cpu=%d vec=0x%x irqs_off=%d\n",
		     smp_processor_id(), sts_lab_vector, irqs_disabled());
	__apic_send_IPI_self(sts_lab_vector);
	barrier();
	udelay(50);
	trace_printk("STS_LAB AFTER cpu=%d vec=0x%x irqs_off=%d\n",
		     smp_processor_id(), sts_lab_vector, irqs_disabled());
}
#else
static inline void sts_lab_gate(void) { }
#endif
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--candidate", action="store_true")
    args = parser.parse_args()
    src = args.source

    core = src / "kernel/sched/core.c"
    anchor = "static void __sched notrace __schedule(int sched_mode)"
    replace(core, anchor, GATE + "\n" + anchor)
    replace(core, "\tklp_sched_try_switch(prev);\n\n\tlocal_irq_disable();",
            "\tklp_sched_try_switch(prev);\n\tsts_lab_gate();\n\n\tlocal_irq_disable();")

    if args.candidate:
        sts = src / "kernel/trace/rv/monitors/sts/sts.c"
        attach_old = '\trv_attach_trace_probe("sts", local_timer_entry, handle_vector_irq_entry);'
        attach_new = (
            '\trv_attach_trace_probe("sts", local_timer_entry, handle_vector_irq_entry);\n'
            '\trv_attach_trace_probe("sts", spurious_apic_entry, handle_vector_irq_entry);\n'
            '\trv_attach_trace_probe("sts", error_apic_entry, handle_vector_irq_entry);\n'
            '\trv_attach_trace_probe("sts", x86_platform_ipi_entry, handle_vector_irq_entry);'
        )
        replace(sts, attach_old, attach_new)
        detach_old = '\trv_detach_trace_probe("sts", local_timer_entry, handle_vector_irq_entry);'
        detach_new = (
            '\trv_detach_trace_probe("sts", local_timer_entry, handle_vector_irq_entry);\n'
            '\trv_detach_trace_probe("sts", spurious_apic_entry, handle_vector_irq_entry);\n'
            '\trv_detach_trace_probe("sts", error_apic_entry, handle_vector_irq_entry);\n'
            '\trv_detach_trace_probe("sts", x86_platform_ipi_entry, handle_vector_irq_entry);'
        )
        replace(sts, detach_old, detach_new)


if __name__ == "__main__":
    main()

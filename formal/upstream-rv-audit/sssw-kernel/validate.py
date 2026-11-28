"""Check KUnit and classify live sssw traces from the QEMU serial log."""

import argparse
from pathlib import Path
import re


def find(lines, start, expression):
    return next((i for i in range(start, len(lines)) if re.search(expression, lines[i])), None)


def classify(text, tid, controlled):
    lines = text.splitlines()
    if not re.search(r"SSSW_LAB END .*warm=1 sent=1 reader_status=0 peer_status=0", text):
        return "inconclusive (harness did not complete)"
    if (not re.search(r"SSSW_LAB READER ret=-1 errno=4 signals=1", text)
            or len(re.findall(r"SSSW_LAB STATS cpu=", text)) != 2):
        return "inconclusive (reader result or trace statistics missing)"
    if re.search(r"\b(?:overrun|dropped events):\s*[1-9]", text, re.I):
        return "inconclusive (trace loss)"

    expected = [
        rf"event_sssw: {tid}: .* -> runnable",
        rf"SSSW_LAB ATTEMPT tid={tid} pending=0",
    ]
    if controlled:
        expected.append(rf"SSSW_LAB RELEASE tid={tid} pending=1")
    expected += [
        rf"SSSW_LAB STATE tid={tid} state=1\b",
        rf"event_sssw: {tid}: runnable x sched_set_state_sleepable -> sleepable",
        rf"sched_switch:.*\bprev_pid={tid}\b.*prev_state=R ==>",
        rf"event_sssw: {tid}: sleepable x sched_switch_yield -> signal_wakeup",
        rf"sched_switch:.*\bnext_pid={tid}\b",
        rf"event_sssw: {tid}: signal_wakeup x sched_switch_in -> signal_wakeup",
        r"signal_deliver:.*\bsig=10\b",
    ]
    if not re.search(rf"signal_generate:.*\bsig=10\b.*\bpid={tid}\b", text):
        return "inconclusive (missing signal_generate)"
    pos = -1
    positions = {}
    for expression in expected:
        found = find(lines, pos + 1, expression)
        if found is None:
            return f"inconclusive (missing {expression})"
        positions[expression] = found
        pos = found

    switch_in_line = positions[rf"event_sssw: {tid}: signal_wakeup x sched_switch_in -> signal_wakeup"]
    deliver_line = positions[r"signal_deliver:.*\bsig=10\b"]
    between = "\n".join(lines[switch_in_line:deliver_line + 1])

    state_zero = re.search(rf"SSSW_LAB STATE tid={tid} state=0\b", between)
    update = re.search(
        rf"event_sssw: {tid}: signal_wakeup x sched_set_state_runnable -> signal_wakeup", between)
    delivery = re.search(rf"event_sssw: {tid}: signal_wakeup x signal_deliver -> runnable", text)
    errors = re.findall(rf"error_sssw: {tid}:.*", text)
    if not errors and not state_zero and not update and delivery:
        return "suppressed runnable update (accepted)"
    if not errors and state_zero and update and delivery:
        return "candidate accepted"
    if (len(errors) == 1 and "sched_set_state_runnable" in errors[0]
            and "signal_wakeup" in errors[0] and not delivery):
        return "tagged rejection"
    return "qualifying trace with unexpected verdict"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("variant", choices=("tagged", "candidate"))
    parser.add_argument("--ungated", action="store_true")
    args = parser.parse_args()
    text = args.log.read_text(errors="replace")
    if not args.ungated:
        assert re.search(r"\bok \d+ rv_test_sssw\s*$", text, re.M), "existing KUnit case failed"
        verdict = "not ok" if args.variant == "tagged" else "ok"
        assert re.search(rf"^\s*{verdict} \d+ rv_test_sssw_wait_completion\s*$", text, re.M), (
            "unexpected KUnit regression verdict")
    trials = re.split(r"SSSW_LAB BEGIN trial=(\d+) tid=(\d+)\s*\n", text)
    assert len(trials) > 1, "no trials captured"
    results = []
    for i in range(1, len(trials), 3):
        number, tid, raw = trials[i:i + 3]
        result = classify(raw, tid, not args.ungated)
        results.append(result)
        print(f"trial {number}, task {tid}: {result}")
    qualifying = [result for result in results if not result.startswith("inconclusive")]
    print(f"{len(qualifying)} qualifying trace(s) from {len(results)} attempt(s)")
    assert all(result == "suppressed runnable update (accepted)" for result in qualifying), (
        f"unexpected live verdict: {qualifying}")
    assert args.ungated or qualifying, "no qualifying controlled trace"


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Cross-check upstream Linux RV monitor models against their generated headers.

For each monitor, parse the .dot specification and the committed C header
independently, then compare state sets, event sets, the initial state, and
every cell of the transition function, including undefined cells.  Guards
on hybrid-automaton edges are reported verbatim from the .dot.

Usage: check_tables.py <kernel-src-root> [--json out.json]

The root needs tools/verification/models and kernel/trace/rv/monitors.
No kernel code is executed; both inputs are parsed as text.
"""
import json
import re
import sys
from pathlib import Path

MONITORS = {
    # name: path of the .dot under tools/verification/models
    "wip": "wip.dot",
    "wwnr": "wwnr.dot",
    "sco": "sched/sco.dot",
    "snroc": "sched/snroc.dot",
    "scpd": "sched/scpd.dot",
    "snep": "sched/snep.dot",
    "sts": "sched/sts.dot",
    "nrp": "sched/nrp.dot",
    "sssw": "sched/sssw.dot",
    "opid": "sched/opid.dot",
}

INIT = "__init_"


def parse_dot(text):
    shapes = {}          # node -> list of shapes in declaration order
    initial = None
    edges = []           # (src, dst, event, guard or None)
    for m in re.finditer(r'\{node \[shape = (\w+)[^\]]*\] "([^"]+)"\}', text):
        shapes.setdefault(m.group(2), []).append(m.group(1))
    for m in re.finditer(r'"([^"]+)" -> "([^"]+)"(?: \[ label = "([^"]*)" \])?;', text):
        src, dst, label = m.group(1), m.group(2), m.group(3)
        if src.startswith(INIT):
            initial = dst
            continue
        for item in label.split("\\n"):
            ev, _, guard = item.partition(";")
            edges.append((src, dst, ev.strip(), guard.strip() or None))
    states = sorted({n for n in shapes if not n.startswith(INIT)} |
                    {s for s, _, _, _ in edges} | {d for _, d, _, _ in edges})
    return {"states": states, "initial": initial, "edges": edges, "shapes": shapes}


def parse_header(text, name):
    def enum(kind):
        m = re.search(r"enum %s_%s \{(.*?)\};" % (kind, name), text, re.S)
        items = [x.strip().rstrip(",") for x in m.group(1).split("\n") if x.strip()]
        sfx = "_" + name
        return [x[: -len(sfx)] for x in items if not x.startswith(("state_max", "event_max"))]

    states, events = enum("states"), enum("events")
    fm = re.search(r"\.function = \{(.*?)\n\t\},\n", text, re.S)
    rows = re.findall(r"\{([^{}]*)\}", fm.group(1))
    table = []
    for row in rows:
        cells = [c.strip() for c in row.split(",") if c.strip()]
        table.append([None if c == "INVALID_STATE" else c[: -len(name) - 1] for c in cells])
    initial = re.search(r"\.initial_state = (\w+)", text).group(1)[: -len(name) - 1]
    finals = [int(x) for x in re.search(r"\.final_states = \{([^}]*)\}", text).group(1).split(",")]
    return {"states": states, "events": events, "table": table,
            "initial": initial, "finals": finals}


def check(root, name, dot_rel):
    dot = parse_dot((root / "tools/verification/models" / dot_rel).read_text())
    hdr = parse_header((root / "kernel/trace/rv/monitors" / name / f"{name}.h").read_text(), name)
    problems = []
    if sorted(hdr["states"]) != dot["states"]:
        problems.append(f"state sets differ: dot={dot['states']} header={hdr['states']}")
    dot_events = sorted({e for _, _, e, _ in dot["edges"]})
    if sorted(hdr["events"]) != dot_events:
        problems.append(f"event sets differ: dot={dot_events} header={hdr['events']}")
    if hdr["initial"] != dot["initial"]:
        problems.append(f"initial differs: dot={dot['initial']} header={hdr['initial']}")
    if len(hdr["table"]) != len(hdr["states"]) or any(len(r) != len(hdr["events"]) for r in hdr["table"]):
        problems.append("table shape mismatch")
    # cell-by-cell, including undefined cells
    dot_fn = {}
    for s, d, e, g in dot["edges"]:
        if (s, e) in dot_fn and dot_fn[(s, e)] != d:
            problems.append(f"nondeterministic dot edge {s} --{e}-->")
        dot_fn[(s, e)] = d
    cells = 0
    for i, s in enumerate(hdr["states"]):
        for j, e in enumerate(hdr["events"]):
            cells += 1
            if hdr["table"][i][j] != dot_fn.get((s, e)):
                problems.append(f"cell ({s},{e}): dot={dot_fn.get((s, e))} header={hdr['table'][i][j]}")
    guards = [(s, e, g) for s, _, e, g in dot["edges"] if g]
    # rvgen convention: initial state first, remaining states sorted
    if hdr["states"] and (hdr["states"][0] != dot["initial"] or hdr["states"][1:] != sorted(hdr["states"][1:])):
        problems.append("header state order is not rvgen's (initial first, rest sorted)")
    finals_hdr = [s for s, f in zip(hdr["states"], hdr["finals"]) if f]
    return {
        "monitor": name,
        "states": hdr["states"],
        "events": hdr["events"],
        "initial": hdr["initial"],
        "table": hdr["table"],
        "finals": finals_hdr,
        "dot_shapes": {k: v for k, v in dot["shapes"].items() if not k.startswith(INIT)},
        "guards": guards,
        "cells_checked": cells,
        "defined_cells": sum(c is not None for r in hdr["table"] for c in r),
        "problems": problems,
    }


def main():
    root = Path(sys.argv[1])
    out = None
    if "--json" in sys.argv:
        out = sys.argv[sys.argv.index("--json") + 1]
    results = [check(root, n, p) for n, p in MONITORS.items()]
    for r in results:
        status = "OK " if not r["problems"] else "BAD"
        print(f"{status} {r['monitor']:6} {len(r['states'])} states x {len(r['events'])} events, "
              f"{r['cells_checked']} cells ({r['defined_cells']} defined), "
              f"initial={r['initial']}, finals={r['finals']}"
              + (f", guards={r['guards']}" if r["guards"] else ""))
        for p in r["problems"]:
            print("    ", p)
    if out:
        Path(out).write_text(json.dumps(results, indent=1))
    sys.exit(1 if any(r["problems"] for r in results) else 0)


if __name__ == "__main__":
    main()

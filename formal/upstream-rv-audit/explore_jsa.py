#!/usr/bin/env python3
"""Explore the JSA 2020 canonical model against upstream per-CPU RV monitors.

Exploratory companion to LinuxRV/UpstreamAudit.lean, which proves the results
that matter. This script found the witnesses used there. Run it on the JSON
from check_tables.py:

    explore_jsa.py tables.json

It prints, for wip, scpd, snep, sco and sts: whether every JSA-legal trace is
accepted under the event maps of UpstreamAudit.lean, with the shortest JSA-legal
counterexample when it is not; every (sts state, JSA event) rejection class;
and the JSA laws that all five monitors together leave unchecked. The JSA
step function is a transcription of JSA2020.canonicalSyncModel.
"""
import json, sys, itertools
from collections import deque
T = {m["monitor"]: m for m in json.load(open(sys.argv[1]))}
P = ["enabled","disabled","scheduling"]; I = ["noIRQ","masked","handling"]; C = ["thread","scheduler"]
EV = ([("preempt",x) for x in ["disable","enable","disableSched","enableSched"]] +
      [("irq",x) for x in ["localDisable","localEnable","hwDisable","hwEnable"]] +
      [("notify",x) for x in ["waking","needResched"]] +
      [("scheduler",x) for x in ["scheduleEntry","scheduleExit"]] +
      [("switch",x) for x in ["switchIn","switchInOther","switchSuspend","switchPreempt","switchOutOther","switchBlocking"]] +
      [("taskState",x) for x in ["setRunnable","setSleepable"]] +
      [("lock",k+"."+a) for k in ["mutex","read","write"] for a in ["lock","blocked","acquired","abandon"]])
assert len(EV)==32
def jstep(s,e):
    p,i,c = s; k,x = e
    if k=="preempt":
        if x=="disable": return ("disabled",i,c) if p=="enabled" else None
        if x=="enable": return ("enabled",i,c) if p=="disabled" else None
        if x=="disableSched": return ("scheduling",i,c) if p=="enabled" else None
        if x=="enableSched": return ("enabled",i,c) if p=="scheduling" and i!="handling" else None
    if k=="irq":
        if x=="localDisable": return (p,"masked",c) if i=="noIRQ" else None
        if x=="localEnable": return (p,"noIRQ",c) if i=="masked" else None
        if x=="hwDisable": return (p,"handling",c) if i=="noIRQ" else None
        if x=="hwEnable": return (p,"noIRQ",c) if i=="handling" else None
    if k=="notify": return s if p!="enabled" and i!="noIRQ" else None
    if k=="scheduler":
        if x=="scheduleEntry": return (p,i,"scheduler") if c=="thread" and i!="handling" else None
        return (p,i,"thread") if c=="scheduler" and i!="handling" else None
    if k=="switch": return s if p=="scheduling" and i=="masked" and c=="scheduler" else None
    if k=="taskState": return s if i!="handling" else None
    if k=="lock": return s if i=="noIRQ" else None
q0=("enabled","noIRQ","thread")
PRE = {"disable":["preempt_disable"],"disableSched":["preempt_disable"],"enable":["preempt_enable"],"enableSched":["preempt_enable"]}
def mapper(mon):
    def f(e):
        k,x=e
        if mon in ("wip","scpd","snep") and k=="preempt": return PRE[x]
        if mon=="wip" and e==("notify","waking"): return ["sched_waking"]
        if mon in ("scpd","snep","sco","sts") and k=="scheduler": return ["schedule_entry" if x=="scheduleEntry" else "schedule_exit"]
        if mon=="sco" and k=="taskState": return ["sched_set_state"]
        if mon=="sts":
            if k=="irq": return {"localDisable":["irq_disable"],"localEnable":["irq_enable"],"hwDisable":["irq_disable","irq_entry"],"hwEnable":["irq_enable"]}[x]
            if k=="switch": return ["sched_switch"]
        return []
    return f
def ustep(m,u,w):
    for ev in w:
        if u is None: return None
        u = m["table"][m["states"].index(u)][m["events"].index(ev)]
    return u
for mon in ["wip","scpd","snep","sco","sts"]:
    m=T[mon]; f=mapper(mon)
    seen={(q0,m["initial"]):[]}; dq=deque([(q0,m["initial"])]); cex=None
    while dq:
        q,u=dq.popleft()
        for e in EV:
            q2=jstep(q,e)
            if q2 is None: continue
            u2=ustep(m,u,f(e))
            tr=seen[(q,u)]+[e]
            if u2 is None:
                if cex is None or len(tr)<len(cex): cex=tr
                continue
            if (q2,u2) not in seen:
                seen[(q2,u2)]=tr; dq.append((q2,u2))
    rel={}
    for (q,u) in seen: rel.setdefault(q,set()).add(u)
    func = all(len(v)==1 for v in rel.values())
    print(f"{mon}: pairs={len(seen)} jsa_states={len(rel)} functional={func} cex={cex}")
    # converse: upstream-legal mapped events that JSA rejects at the paired state
    gaps=set()
    for (q,u) in seen:
        for e in EV:
            w=f(e)
            if not w: continue
            if jstep(q,e) is None and ustep(m,u,w) is not None: gaps.add((e,q,u))
    print("   upstream accepts but JSA rejects (sample):", sorted(gaps)[:4], "count", len(gaps))

print("\n--- sts: every (JSA state, sts state, event) where JSA allows and sts rejects ---")
m=T["sts"]; f=mapper("sts")
seen={(q0,m["initial"]):[]}; dq=deque([(q0,m["initial"])]); rej={}
while dq:
    q,u=dq.popleft()
    for e in EV:
        q2=jstep(q,e)
        if q2 is None: continue
        u2=ustep(m,u,f(e)); tr=seen[(q,u)]+[e]
        if u2 is None:
            key=(u,e)
            if key not in rej or len(tr)<len(rej[key]): rej[key]=tr
            continue
        if (q2,u2) not in seen: seen[(q2,u2)]=tr; dq.append((q2,u2))
for (u,e),tr in sorted(rej.items(), key=lambda kv: len(kv[1])):
    print(f"sts={u:18} rejects {e}  shortest JSA-legal witness: {[x[1] for x in tr]}")

print("\n--- joint upstream per-CPU monitors (wip, scpd, snep, sco, sts) vs JSA: blind spots ---")
mons=["wip","scpd","snep","sco","sts"]
def ujoint(us, e):
    out=[]
    for mon,u in zip(mons,us):
        u2=ustep(T[mon],u,mapper(mon)(e))
        if u2 is None: return None
        out.append(u2)
    return tuple(out)
# explore all *upstream-joint-legal* traces (JSA state tracked only where JSA allows)
init=tuple(T[m]["initial"] for m in mons)
# states: (jsa state or 'X' if JSA already rejected, joint upstream)
seen={(q0,init):[]}; dq=deque([(q0,init)]); blind={}
while dq:
    q,us=dq.popleft()
    for e in EV:
        us2=ujoint(us,e)
        if us2 is None: continue
        q2=jstep(q,e)
        tr=seen[(q,us)]+[e]
        if q2 is None:
            key=e[0] if e[0]!="switch" else "switch"
            if e[0] in ("lock","notify","taskState","irq"):  # report all classes
                key=e
            if key not in blind or len(tr)<len(blind[key]): blind[key]=tr
            continue
        if (q2,us2) not in seen: seen[(q2,us2)]=tr; dq.append((q2,us2))
for k,tr in sorted(blind.items(), key=lambda kv: len(kv[1])):
    print(f"JSA rejects {k} that all five upstream monitors accept; witness {[x[1] for x in tr]}")

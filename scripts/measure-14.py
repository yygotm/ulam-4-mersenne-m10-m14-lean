"""Measure the complete container workload, including toolchain setup."""
from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
from subprocess import Popen, TimeoutExpired
from sys import argv, exit
from time import monotonic

cgroup = Path("/sys/fs/cgroup")
started = monotonic()
print("COMMAND", argv[1:], flush=True)
process = Popen(["timeout", "--kill-after=5s", "14390s", *argv[1:]])
while process.poll() is None:
    try:
        process.wait(timeout=120)
    except TimeoutExpired:
        current = (cgroup / "memory.current").read_text().strip()
        peak = (cgroup / "memory.peak").read_text().strip()
        anon = (cgroup / "memory.stat").read_text().splitlines()
        anon = next(line.split()[1] for line in anon if line.startswith("anon "))
        print(f"MONITOR seconds={monotonic()-started:.1f} current_bytes={current} peak_bytes={peak} anon_bytes={anon}", flush=True)
status = process.wait()
peak = (cgroup / "memory.peak").read_text().strip()
events = (cgroup / "memory.events").read_text().replace("\n", "; ")
rss = getrusage(RUSAGE_CHILDREN).ru_maxrss
print(f"MEASURE elapsed_seconds={monotonic()-started:.3f} cgroup_peak_bytes={peak} max_rss_KiB={rss} status={status}", flush=True)
print(f"MEMORY_EVENTS {events}", flush=True)
exit(status)

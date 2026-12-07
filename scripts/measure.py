"""Run the specified command and log wall time and the container's memory peak."""
from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
from subprocess import run, TimeoutExpired
from sys import argv, exit
from time import monotonic

cgroup = Path("/sys/fs/cgroup")
start = monotonic()
print("COMMAND", argv[1:], flush=True)
try:
    result = run(["timeout", "--kill-after=5s", "3540s", *argv[1:]], check=False)
    status = result.returncode
except TimeoutExpired:
    status = 124
elapsed = monotonic() - start
peak = (cgroup / "memory.peak").read_text().strip()
events = (cgroup / "memory.events").read_text().replace("\n", "; ")
rss = getrusage(RUSAGE_CHILDREN).ru_maxrss
print(f"MEASURE elapsed_seconds={elapsed:.3f} cgroup_peak_bytes={peak} max_rss_KiB={rss} status={status}", flush=True)
print(f"MEMORY_EVENTS {events}", flush=True)
exit(status)

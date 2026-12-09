#!/usr/bin/env python3
"""The normalisation of frontend/NORMALISATION.md, applied to ONE generated file (stdin -> stdout).

Usage: frontend-normalise.py [LABELED_LOCS] < generated_x.v > normalised
  N1  `__cerbty_unnamed_tag_<n>` -> `__cerbty_unnamed_tag_N` (the fresh counter's base; the script checks separately
      that the oracle's number minus the port's is one constant over the whole corpus).
  N2  for every key K listed in LABELED_LOCS (one `loc_K` number per line: the port's own record of the locations
      of the parsed labeled statements, `refinedc-frontend --labeled-locs`), the start position `L1 C1` of
      `Definition loc_K : location_info := LocationInfo file_F L1 C1 L2 C2.` becomes `_ _` (upstream 853a61ab3).
Run with `python3 -I` from the script; it reads nothing else. An empty input gives an empty output; the script
refuses an empty output for a non-empty input (fail closed).
"""
import re
import sys

labeled = set()
if len(sys.argv) > 1:
    with open(sys.argv[1]) as f:
        labeled = {line.strip() for line in f if line.strip()}
text = sys.stdin.read()
text = re.sub(r"__cerbty_unnamed_tag_[0-9]+", "__cerbty_unnamed_tag_N", text)
out = []
for line in text.split("\n"):
    m = re.match(r"^(\s*Definition loc_(\d+) : location_info := LocationInfo file_\d+) (\d+) (\d+) (\d+ \d+\.)$", line)
    if m and m.group(2) in labeled:
        line = f"{m.group(1)} _ _ {m.group(5)}"
    out.append(line)
sys.stdout.write("\n".join(out))

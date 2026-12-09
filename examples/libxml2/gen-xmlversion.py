#!/usr/bin/env python3
"""Generate libxml/xmlversion.h from the pinned libxml2 template.

usage: gen-xmlversion.py LIBXML2_TREE OUT_FILE

The pinned tree is unconfigured, so its include/libxml/xmlversion.h.in still
holds @TOKEN@ markers. This writes the header a build would generate, with the
configuration below. The output is rebuildable (check.sh writes it to the
ignored .gen/): do not commit it. Any marker without a value here is an error, so a template that
gains or renames a marker cannot be substituted silently.
"""
import re
import sys
from pathlib import Path

# The configuration the libxml2 client work is stated for: no threads, no
# per-thread allocator, and none of the features that need a library the
# Cerberus runtime does not provide (HTTP, iconv, ICU, zlib) or debug output.
WITH = {
    "THREADS": 0, "THREAD_ALLOC": 0, "HTTP": 0, "ICONV": 0, "ICU": 0,
    "DEBUG": 0, "ZLIB": 0,
    "OUTPUT": 1, "PUSH": 1, "READER": 1, "PATTERN": 1, "WRITER": 1, "SAX1": 1,
    "VALID": 1, "HTML": 1, "C14N": 1, "CATALOG": 1, "XPATH": 1, "XPTR": 1,
    "XINCLUDE": 1, "ISO8859X": 1, "REGEXPS": 1, "RELAXNG": 1, "SCHEMAS": 1,
    "SCHEMATRON": 1, "MODULES": 1,
}


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    tree, out = Path(sys.argv[1]), Path(sys.argv[2])
    version = (tree / "VERSION").read_text().strip()
    m = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)", version)
    if not m:
        print(f"gen-xmlversion: unexpected VERSION {version!r}", file=sys.stderr)
        return 1
    major, minor, micro = map(int, m.groups())
    values = {
        "VERSION": version,
        # CMakeLists.txt: major * 10000 + minor * 100 + micro
        "LIBXML_VERSION_NUMBER": str(major * 10000 + minor * 100 + micro),
        "LIBXML_VERSION_EXTRA": "",  # CMakeLists.txt's default
        "MODULE_EXTENSION": ".so",
    }
    values.update({f"WITH_{k}": str(v) for k, v in WITH.items()})
    template = (tree / "include/libxml/xmlversion.h.in").read_text()
    marker = re.compile(r"@([A-Z][A-Z0-9_]*)@")
    found = set(marker.findall(template))
    missing, unused = sorted(found - values.keys()), sorted(values.keys() - found)
    if missing or unused:
        print(f"gen-xmlversion: template markers changed; no value for {missing}, "
              f"no marker for {unused}", file=sys.stderr)
        return 1
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(marker.sub(lambda t: values[t.group(1)], template))
    return 0


if __name__ == "__main__":
    sys.exit(main())

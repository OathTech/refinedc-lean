#!/usr/bin/env python3
"""Acquire independent, pinned Lake dependencies; never build or update them."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontend", action="store_true", help="also acquire the frontend's dependencies (cerberus-lean, LemLib)")
    parser.add_argument("--check", action="store_true", help="verify existing clones without acquiring")
    parser.add_argument("--source", action="append", default=[], metavar="NAME=URL_OR_PATH",
                        help="explicit acquisition source for a dependency in the selected manifests")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    def git(*command, capture=True):
        return subprocess.run(["git", *map(str, command)], check=True, text=True,
                              stdout=subprocess.PIPE if capture else None).stdout

    manifests = [root / "lake-manifest.json"]
    if args.frontend:
        manifests.append(root / "frontend/lake-manifest.json")
    packages = {}
    for manifest in manifests:
        for package in json.loads(manifest.read_text())["packages"]:
            if package["type"] != "git":
                continue
            name = package["name"]
            if name in packages and any(packages[name][k] != package[k] for k in ("url", "rev")):
                raise ValueError(f"conflicting committed pins for {name}")
            packages[name] = package
    sources = {}
    for option in args.source:
        name, sep, source = option.partition("=")
        if not sep or not source or name not in packages or name in sources:
            parser.error(f"invalid, duplicate or unselected dependency source: {option}")
        sources[name] = source
    if args.check and sources:
        parser.error("--check does not acquire sources")
    dest_root = root / ".lake/packages"
    if not dest_root.resolve().is_relative_to(root):
        raise ValueError(".lake/packages must belong to this checkout, not a symlink outside it")
    if not args.check:
        dest_root.mkdir(parents=True, exist_ok=True)
    for name, package in packages.items():
        dest = dest_root / name
        if dest.is_symlink():
            raise ValueError(f"refusing shared dependency symlink: {dest}")
        if not dest.exists():
            if args.check:
                raise ValueError(f"missing dependency: {dest}")
            source = sources.get(name, package["url"])
            print(f"Acquire {name} from {source} at {package['rev']}", flush=True)
            with tempfile.TemporaryDirectory(prefix=f".{name}-acquire-", dir=dest_root) as scratch:
                stage = Path(scratch) / "repo"
                git("clone", "--no-checkout", "--no-hardlinks", source, stage, capture=False)
                git("-C", stage, "checkout", "--detach", package["rev"], capture=False)
                git("-C", stage, "remote", "set-url", "origin", package["url"])
                shutil.move(stage, dest)
        if not (dest / ".git").is_dir():
            raise ValueError(f"not an independent Git clone: {dest}")
        actual = git("-C", dest, "rev-parse", "HEAD").strip()
        if actual != package["rev"]:
            raise ValueError(f"{name}: pin drift: {actual} != {package['rev']}; existing clone left unchanged")
        if git("-C", dest, "status", "--porcelain", "--untracked-files=all").strip():
            raise ValueError(f"{name}: dirty dependency; existing clone left unchanged")
        if git("-C", dest, "config", "--get", "remote.origin.url").strip() != package["url"]:
            raise ValueError(f"{name}: origin differs from the committed URL; existing clone left unchanged")
        if (dest / ".git/objects/info/alternates").exists():
            raise ValueError(f"{name}: shared object store is unsupported")
        print(f"{name}: pinned independent clone ready")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        raise SystemExit(f"setup-lean-deps: {error}") from error

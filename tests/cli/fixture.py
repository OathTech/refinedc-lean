"""Temporary projects for the translator's controls.

A project that is built must find the RefinedC library already compiled, so it takes the library by path and uses the
repository's fetched packages. Those paths are relative, so such a project is two directories below the repository
root, in `.tmp/`. This is an arrangement for the repository's own checks: a project of your own has an ordinary
`require` and its own packages (docs/SETUP.md).
"""
from pathlib import Path
import shutil
import tempfile

REPO = Path(__file__).resolve().parents[2]
TRANSLATOR = REPO / "frontend/.lake/build/bin/refinedc-frontend"
LAKEFILE = 'name = "{0}"\ndefaultTargets = ["{0}"]\n{1}\n[[lean_lib]]\nname = "{0}"\nglobs = ["{0}.+"]\n'
LIBRARY = 'packagesDir = "../../.lake/packages"\n\n[[require]]\nname = "RefinedC"\npath = "../.."\n'


def temporary_buildable_project(test, prefix):
    """A project `ExampleProject` in `.tmp/`, removed when `test` ends."""
    (REPO / ".tmp").mkdir(exist_ok=True)
    temporary = tempfile.TemporaryDirectory(dir=REPO / ".tmp", prefix=prefix)
    test.addCleanup(temporary.cleanup)
    directory = Path(temporary.name)
    shutil.copy(REPO / "lean-toolchain", directory / "lean-toolchain")
    (directory / "lakefile.toml").write_text(LAKEFILE.format("ExampleProject", LIBRARY))
    return directory


def write_unbuilt_project(directory, name="proofs"):
    """Make `directory` a package whose modules are only translated: its lakefile names the library, nothing loads it."""
    directory = Path(directory)
    (directory / "lakefile.toml").write_text(LAKEFILE.format(name, ""))
    return directory

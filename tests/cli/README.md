# The translator's controls

`test_controls.py` drives `refinedc-frontend` and `lake build` on small C
sources in a temporary package (`fixture.py`):

- false contracts that are translated and must fail in `lake build`, each
  with a true twin that must build, and a contract that must be listed as
  `ASSUMED`;
- a table of sources that the translator must refuse (exit 1, no module
  written);
- the library each mode's specification module imports.

It needs a built checkout and the built frontend. `scripts/check-frontend.sh`
runs it: it is the gate for changes to the frontend. A new closed false
result gets a control or a line in the refusal table. What a message says is
not tested.

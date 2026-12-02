Finite checks for “Rainbow six-cycles in completely balanced colorings”

From this directory, in a Python environment with numpy, scipy, python-sat
and z3-solver installed, run

    python replay.py

Keep assertions enabled. An inconsistency, unknown solver status, exhausted
case budget or change to the expected case enumeration stops the replay.
The implementation was tested with NumPy 2.5.5, SciPy 1.18.1, python-sat
1.9.dev25 and z3-solver 5.4.1.0. Dependencies provide the CaDiCaL 195
and Glucose 4 Boolean solvers and Z3 rational linear arithmetic. Each
unsatisfiable core used to exclude a support is rechecked by Glucose.
The dual inequalities are assembled from integer and Fraction inputs.
The replay runs offline.

The first stages check the permutation bounds and rational dual
inequalities. The exact three-row tests use the rational solver even
though the research code also includes an optional numerical search.
The fourth-row tests use Boolean unsatisfiability and rational linear
arithmetic. The indexed JSONL root files supply convenient names for
the recursive cases. The replay re-enumerates all of those graph pairs
and checks the complete allowed cell list of every entry. Floating-point
witnesses retained in the last field of these files are ignored.

The result is a computer-assisted mathematical proof with the stated
software trust base. A reader can review the reductions in the paper and
the translations into constraints in the scripts. It is not a Lean proof
certificate. The upstream Lean theorem has not been imported as evidence.

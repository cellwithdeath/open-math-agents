# Sun's linear extension of the Erdős–Heilbronn conjecture — Lean 4

With Lean's elan and Git installed, unpack into a new directory, open a shell there,
and run:

```sh
lake exe cache get
lake --wfail build SunWeightedEH.Main
lake env lean -DwarningAsError=true SunWeightedEH/Main.lean
```

The last command prints the axioms of the final theorem, even if Lake has cached its target.
`SunWeightedEH/Statement.lean` defines the paper's conjecture; `SunWeightedEH/Main.lean`
proves it, in packaged and explicit set-cardinality forms. Only the 24 proof modules from
that import closure are needed. `verification.log` records their hashes and the actual clean
rebuild in the original pinned Windows Lake environment. The above standalone Lake wrapper
is provided for portability and does not include any compiled `.olean` proof files.

Source: Z.-W. Sun and L.-L. Zhao, arXiv:0810.0467v7, Conjecture 1.1 (printed p. 3);
Graz 2016, slide 6. Kernel validation is not a claim of priority or peer review.

# A counterexample to Sun’s disjoint left cosets conjecture

[Construction and tables](manuscript.md) · [Lean theorem](lean/Sun316709.lean) · [source hashes and axiom report](lean/verification.log) · [Sun’s original question](https://mathoverflow.net/questions/316709/a-challenging-problem-on-disjoint-cosets).

There are 2,161 pairwise disjoint left cosets in a group of order 12,960. For **every** distinct pair of rows the gcd of the two subgroup indices is 2,160, rather than at least 2,161. This refutes the general-group assertion, not the special case of the integers. No minimality claim is made.

## Reproduce the finite certificate

Run in this directory. Each script reconstructs the witness without downloading data, running a search solver or reading the other scripts’ output.

```sh
python -I -B sunprize_coset_h4alt_compact.py
node sunprize_coset_h4alt_replay.mjs
python -I -B sunprize_coset_helper4_final_audit.py
```

## Rebuild in Lean 4

With elan and Git installed, run in `lean/`:

```sh
lake exe cache get
lake --wfail build Sun316709
lake env lean -DwarningAsError=true -DmaxHeartbeats=4000000 -DmaxRecDepth=16384 Sun316709.lean
```

The final declarations are `Sun316709.explicit_counterexample` and `Sun316709.not_sun_disjoint_left_cosets`. The original clean-build log records the exact hashes of all five proof modules. Its final axiom report lists seven `native_decide` computation dependencies in addition to `propext`, `Classical.choice` and `Quot.sound`. This is **not** a three-axiom-only kernel proof. The independent scripts let readers check the finite witness without relying on Lean’s native evaluator.

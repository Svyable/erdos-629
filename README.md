# Erdős Problem 629, variant `n_two`: `n(2) = 6`

**Label: unconditional classical formalization, proved from first
principles — not new mathematics, not a novel resolution, not
conditional, not a reduction.** Registry-formalization row only.

`n(k)` is the least number of vertices of a bipartite (`Colorable 2`)
graph whose list chromatic number exceeds `k` (definition and
statement verbatim from google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/629.lean`, main `9c07ad10`, fetched
live 2026-12-11, Apache-2.0; `IsKChoosable` / `listChromaticNumber`
verbatim from FormalConjecturesForMathlib, Apache-2.0). This package
proves, in Lean 4 / Mathlib `v4.33.1`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos629.erdos_629.variants.n_two` | `n 2 = 6` | Erdős–Rubin–Taylor [ERT80] |

Not claimed: the main problem (open), `n_three`, `hmt_recursion`,
`ert_bounds` for general `k`, `property_b`, `radhakrishnan_srinivasan`.
Threshold correction proved here: `n 0 = 1`, `n 1 = 2`, the ERT bound
statement holds at `k = 1` and fails at `k = 0`, so the fc hypothesis
`1 ≤ k` is sharp (supplementary; not a registry row). The
`hmt_recursion` and `ert_bounds` variants are general-`k` results and
were assessed not cheap; they remain open here. A Palomar registry
scan on 2026-12-11 found no entry for problem 629, and
formal-conjectures states `n_two` as a `sorry` with no `formal_proof`
link — so no proof was ported; `Solution.lean` is original.

## Proof

- **Upper bound:** `K_{2,4}` on `Fin 6` is 2-colourable but not
  2-choosable (lists `{0,1}, {2,3}` on the part of size 2; `{0,2},
  {0,3}, {1,2}, {1,3}` on the part of size 4), so its list chromatic
  number exceeds 2. Reading `sInf` as a minimum uses the greedy bound
  (a finite graph is `|V|`-choosable), proved in the file.
- **Lower bound:** a bipartite graph on ≤ 5 vertices is 2-choosable.
  One part `A` has `|A| ≤ 2`; `|A| ≤ 1` is immediate. If `|A| = 2`
  then the other part has ≤ 3 vertices: if the two lists on `A` share
  a colour, use it on both; if disjoint, each vertex of the other
  part adjacent to both of `A` forbids at most one of the four colour
  pairs (four forbidden pairs would need four distinct such
  vertices), so a good pair exists and every remaining vertex keeps
  an available colour.

No `native_decide`, no extra axioms; `decide` is used only on
concrete `Fin 6` / `Fin 2` facts.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit
python3 scripts/check-statements.py
```

CI builds both modules, requires the theorem to depend only on
`propext`, `Classical.choice`, `Quot.sound`, and runs statement
checks with falsifier controls (mutated signature/definition/`sorry`
must be rejected). `Challenge.lean` carries the comparator `sorry`
by design; the solution path has none.

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.

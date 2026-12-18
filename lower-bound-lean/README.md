# Fourier Entropy–Influence Lower Bound (`C_71 > 6521851167688 / 10^12`)

This package proves `Tao71a.fei_c71_verified_certificate` in Lean 4.36.0 (`Mathlib v4.36.0`) for [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/71a.html) constant `71a` (both `C_mon` and `C_71`), with rational threshold `q = 6521851167688 / 10^12 = 6.521851167688`.

`Challenge.lean` states the Boolean Fourier–Walsh definitions and target theorem `Tao71a.fei_c71_verified_certificate` and contains the only placeholder `sorry` (for Comparator). `Solution.lean` proves the identical statement without importing `Challenge.lean`.

## Prior Lower Bounds

This is a small incremental numerical improvement over the closest published thresholds (`7e-12` above `[Kaw2026-71a]`):

| Published Threshold | Reference | Status | Exact Difference vs. `6.521851167688` |
| :--- | :--- | :--- | :--- |
| `> 6.521851167347822397` | `[Vat2026]` | Unstarred | `3.40177603e-10` |
| `> 6.52185116767*` | `[Gu2026]` | Starred (`*`) | `1.8e-11` |
| `> 6.521851167681*` | `[Kaw2026-71a]` | Starred (`*`) | `7e-12` |
| `> 6521851167688 / 10^12 = 6.521851167688` | This work | Unreviewed Lean 4.36.0 formalization | — |

Entries marked `*` indicate minimal verification status in `teorth/optimizationproblems`.

## Key Numerical Parameters

| Parameter | Value | Source File |
| :--- | :--- | :--- |
| Target threshold `q` | `6521851167688 / 10^12` | `Challenge.lean`, `Solution.lean` |
| Stage schedule | Base stage `T0` (no external arms) + 8 dependent stages `T1–T8` (`66` joint steps, `5` `expand9` steps, `497` stored intervals) | `C71a/CertFinal.lean`, `C71a/CertStates.lean` |
| Seed gate | 18-variable monotone gate, uniform mean `59 / 131072` | `C71a/Round.lean` |
| Invariant interval `B` & split | `[899 / 2000000, 903 / 2000000]`, split `451 / 1000000` | `C71a/Jet.lean` |
| Fixed-point integer scale | `2^96` | `C71a/Interval.lean` |
| Quadratic penalty | `1 / 30` | `C71a/Jet.lean` |
| Curvature weight `A` | `531 / 100` | `C71a/Jet.lean` |
| Potential shift | `23975 / 10000000` | `C71a/Jet.lean` |
| Lyapunov drift threshold `DRIFT` | `10^-12` | `C71a/CoreEval.lean` |
| Minimum per-round Lyapunov gain | `5 * 10^-13` | `C71a/CoreD4.lean` |

## Module Structure

- `Challenge.lean` — Boolean Fourier–Walsh specification adapted from `whetstone-math` (GitHub: `outside-context`), `tao-c71-verification` (commit `6a964735`, Apache-2.0), with threshold updated to `6521851167688 / 10^12`.
- `C71a/FourierUniform.lean` — Uniform Boolean Fourier analysis and O'Donnell–Tan block-composition theorem (`odonnell_tan_lower_bound`), adapted from `whetstone-math`.
- `C71a/FourierBiased.lean` — Product-measure (`p`-biased) Fourier–Walsh analysis, `psiB` potential, dual gate symmetry, and `sigmaCompose_spec`.
- `C71a/AG23Core.lean`, `C71a/AG23Eq2.lean` — 9-variable `AG(2,3)` core, isolated gap-edge injection `agInject`, monotonicity, and private-edge `psiB` decomposition.
- `C71a/PlainBound.lean`, `C71a/BaseEq.lean` — Entropy Taylor/symmetry bounds, quadratic penalty lemma for self-dual marked gates, and recursive base sequence `baseR`/`baseW`.
- `C71a/Interval.lean`, `C71a/Jet.lean` — `2^96`-scaled integer interval arithmetic, certified `atanh`-series logarithms, 2-jet arithmetic (`JMem`, `JGe`), and edge-factor bounds.
- `C71a/CertTable.lean`, `C71a/TableDefs.lean`, `C71a/TableInv.lean`, `C71a/TableOrb.lean`, `C71a/TableRows.lean`, `C71a/TableBridge.lean` (`C71a/TableProof.lean` is an import aggregator for `TableDefs`–`TableRows`) — `G_72` and `D_4` orbit tables, generator invariance proofs, and sparse Fourier evaluation.
- `C71a/CoreEval.lean`, `C71a/CoreD4.lean` — Computable 2-jet evaluators for base recursion, corner gate, arm/joint/expand9 transitions, closing gate, and Lyapunov branch checks, plus soundness proofs for monotone gates.
- `C71a/Round.lean` — 18-variable monotone seed gate, finite-round Lyapunov induction, dictator exclusion (`I[f] > 1`), and transport to `Fin n -> Bool`.
- `C71a/CertBase.lean`, `C71a/CertStates.lean`, `C71a/Cert_*.lean`, `C71a/CertFinal.lean` — Sharded `decide +kernel` certificate checks for all 71 transitions (`66` joint + `5` expand9), environment/closing gate, and both Lyapunov branches.
- `Solution.lean` — Final theorem and FEI transfer.

## Scope & Limitations

- **Catalog constant inference**: Lean proves the existence of a finite balanced monotone witness `f` with `I[f] > 1` and `H[f] / (I[f] - 1) > q`, together with `C > q` for every admissible monotone or general FEI constant `C`. Because this single witness yields a uniform strict gap `q < H[f] / (I[f] - 1) <= C` for every admissible `C`, taking the infimum (with the usual extended-real convention) gives both `C_mon > q` and `C_71 > q`. The universal bounds in conjuncts 4 and 5 would hold vacuously if no finite universal FEI constant existed (the FEI conjecture remains open); conjunct 3 explicitly records the witness realizing the gap. Lean does not define `sInf` or prove `C_71 >= C_mon` directly.
- **Witness dimension**: The proof establishes a finite witness without extracting its dimension or an explicit truth table.
- **Verification boundary**: The package contains 59 `.lean` files. `Solution.lean` and all 57 modules under `C71a/` contain no `sorry`, `admit`, custom `axiom`, `native_decide`, or `set_option` overrides; `Challenge.lean` contains the only `sorry`. All orbit and `2^96`-scaled 2-jet certificate checks run inside Lean via `decide +kernel`. Axioms: `[propext, Quot.sound, Classical.choice]`.
- **Offline data**: The multi-stage arm schedule and certificate tables were computed offline (search scripts are not included); all certificate inequalities and soundness lemmas are checked inside Lean.
- **Review status**: No independent referee report is included (`review.status: "unreviewed"`).

## Building & Verification

Requires Lean `v4.36.0` and the Mathlib revision pinned in `lake-manifest.json`. From this directory:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

External specification checking is not invoked by `lake build` and must be run separately against `comparator.json` with Comparator. `SHA256SUMS.txt` in this directory covers all tracked files inside `lower-bound-lean/` outside itself.

## References

- **`[Gu2026]`** Alex Gu, *Conditionally shared inputs and a lower bound for the Fourier Entropy-Influence constant of monotone Boolean functions* (companion repository under GitHub account `FireflySentinel`, MIT License, commit `6e9d42ee5eaaa806103f00ae67a7f1a975158f19`, path `fourier-entropy-influence`; full URL and verbatim MIT notice in `formalization.yaml` and `../THIRD_PARTY_NOTICES.md`).
- **`[Vat2026]`** J. Vats, *Breaking the Fourier Entropy-Influence Lower Bound Record via Single-Variable Fixing and Edge-Gap Injection on AG(2,3)*, `doi:10.5281/zenodo.24602034` (independently formalized in Lean 4 by `whetstone-math` (GitHub: `outside-context`), `tao-c71-verification`, `doi:10.5281/zenodo.24777753`, commit `6a9647357c20d5b06cc299ca65d31452829062bc`, Apache-2.0).
- **`[Kaw2026-71a]`** R. R. Kawane, *Improved Lower Bound for the Monotone and General Fourier Entropy-Influence Constants*, `doi:10.5281/zenodo.25248544`.
- **R. O'Donnell and L.-Y. Tan (2013)**: *A Composition Theorem for the Fourier Entropy-Influence Conjecture*, `doi:10.1007/978-3-642-39206-1_66`.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0. See [`../LICENSE`](../LICENSE), [`../NOTICE`](../NOTICE), and [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).

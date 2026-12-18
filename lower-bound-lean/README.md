# Fourier Entropy–Influence Lower Bound (`C_71 > 6521851167688 / 10^12`)

This package proves `Tao71a.fei_c71_verified_certificate` in Lean 4.36.0 (`Mathlib v4.36.0`) with threshold `6521851167688 / 10 ^ 12` (`6.521851167688`) for the Fourier Entropy–Influence constant `C_71` (and monotone constant `C_mon`, constant `71a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/71a.html)), using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

`Challenge.lean` states the Boolean Fourier–Walsh definitions and target theorem `Tao71a.fei_c71_verified_certificate` (with its sole isolated Comparator placeholder `sorry`). `Solution.lean` proves the identical statement without importing `Challenge.lean`.

## Prior Lower Bounds

| Lower Bound | Reference | Status | Margin below `6.521851167688` |
| :--- | :--- | :--- | :--- |
| `> 6.521851167347822397` | `[Vat2026]` | Unstarred | `> 3.40e-10` |
| `> 6.52185116767*` | `[Gu2026]` | Starred (`*`) | `1.8e-11` |
| `> 6.521851167681*` | `[Kaw2026-71a]` | Starred (`*`) | `7e-12` |
| `> 6521851167688 / 10^12 = 6.521851167688` | This work | Unreviewed Lean 4.36.0 formalization | — |

## Module Structure

- `Challenge.lean` — Unweakened Boolean Fourier–Walsh definitions and target theorem statement (adapted from `outside-context/tao-c71-verification` at commit `6a964735`, Apache-2.0, with threshold updated to `6521851167688 / 10 ^ 12`).
- `C71a/FourierUniform.lean` — Uniform Boolean Fourier analysis and O'Donnell–Tan block-composition theorem (`odonnell_tan_lower_bound`).
- `C71a/FourierBiased.lean` — Product-measure (`p`-biased) Fourier–Walsh analysis, `psiB` potential, dual gate symmetry, and `sigmaCompose_spec`.
- `C71a/AG23Core.lean`, `C71a/AG23Eq2.lean` — The 9-variable `AG(2,3)` core, isolated gap-edge injection `agInject`, monotonicity, and the exact private-edge `psiB` decomposition.
- `C71a/PlainBound.lean`, `C71a/BaseEq.lean` — Entropy Taylor/symmetry bounds, quadratic penalty lemma for self-dual marked gates, and the recursive base sequence `baseR`/`baseW`.
- `C71a/Interval.lean`, `C71a/Jet.lean` — `2^96`-scaled arbitrary-precision integer interval arithmetic, certified `atanh`-series logarithms, 2-jet arithmetic (`JMem`, `JGe`), and edge-factor bounds.
- `C71a/CertTable.lean`, `C71a/TableDefs.lean`, `C71a/TableInv.lean`, `C71a/TableOrb.lean`, `C71a/TableRows.lean`, `C71a/TableProof.lean`, `C71a/TableBridge.lean` — Kernel-verified `G_72` and `D_4` orbit decompositions, generator-reduced invariance checks, and sparse Fourier-shift evaluation rows.
- `C71a/CoreEval.lean`, `C71a/CoreD4.lean` — Computable 2-jet evaluators for base recursion, corner gate, arm/joint/expand9 transitions, closing gate, and Lyapunov branch checks, together with soundness proofs for monotone gates.
- `C71a/Round.lean` — 18-variable monotone seed gate (exact uniform mean `59 / 131072`), finite-round Lyapunov induction, dictator exclusion (`I[f] > 1`), and transport to `Fin n → Bool`.
- `C71a/CertBase.lean`, `C71a/CertStates.lean`, `C71a/Cert_*.lean`, `C71a/CertFinal.lean` — Sharded in-kernel certificate checks (`decide +kernel`) covering all 66 `joint` steps, 5 `expand9` steps, environment verification, closing gate, and both Lyapunov branches on `B = [899/2000000, 903/2000000]` (split `451/1000000`, curvature weight `A = 531/100`).
- `Solution.lean` — Final proof of `Tao71a.fei_c71_verified_certificate` matching `Challenge.lean`.

## Scope & Limitations

- **Witness dimension**: The Lean theorem proves the existence of a finite balanced monotone Boolean function `f : (Fin n → Bool) → Bool` with `I[f] > 1` and `H[f] / (I[f] - 1) > 6521851167688 / 10^12`; the witness dimension `n` is non-effective (obtained via `exists_nat_gt` on the strictly increasing Lyapunov potential).
- **Verification boundary**: The package contains 59 `.lean` files. `Solution.lean` and all 57 modules under `C71a/` contain zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `set_option` overrides; the sole `sorry` is the Comparator placeholder in `Challenge.lean`. All orbit and `2^96`-scaled 2-jet certificate checks run inside Lean via `decide +kernel`; axioms: `[propext, Quot.sound, Classical.choice]`.
- **Offline data**: The 8-tier arm schedule and certificate tables were computed offline (search scripts are not included); all certificate inequalities and soundness lemmas are checked inside Lean.
- **Review status**: This formalization has not undergone independent external human peer review (`review.status: "unreviewed"`).

## Building & Verification

Requires Lean `v4.36.0` and Mathlib commit pinned in `lake-manifest.json`. From this directory:

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

External specification checking is not invoked by `lake build` and must be run separately against `comparator.json` with Comparator.

**Integrity**: `SHA256SUMS.txt` in this directory covers all tracked files inside `lower-bound-lean/` outside itself; repository-root files (`README.md`, `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES.md`, `.gitattributes`, `.gitignore`) are covered by `../SHA256SUMS.txt`.

## References

- **`[Gu2026]`** A. Gu, *Conditionally shared inputs and a lower bound for the Fourier Entropy-Influence constant of monotone Boolean functions* (companion repository `FireflySentinel`, commit `6e9d42ee5eaaa806103f00ae67a7f1a975158f19`, `fourier-entropy-influence`; full URL in `formalization.yaml` and `../THIRD_PARTY_NOTICES.md`).
- **`[Vat2026]`** J. Vats, *Breaking the Fourier Entropy-Influence Lower Bound Record via Single-Variable Fixing and Edge-Gap Injection on AG(2,3)*, `doi:10.5281/zenodo.24602034` (independently formalized in Lean 4 by `outside-context/tao-c71-verification`, `doi:10.5281/zenodo.24777753`, commit `6a9647357c20d5b06cc299ca65d31452829062bc`, Apache-2.0).
- **`[Kaw2026-71a]`** R. R. Kawane, *Improved Lower Bound for the Monotone and General Fourier Entropy-Influence Constants*, `doi:10.5281/zenodo.25248544`.
- **R. O'Donnell and L.-Y. Tan (2013)**: *A Composition Theorem for the Fourier Entropy-Influence Conjecture*, `doi:10.1007/978-3-642-39206-1_66`.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0. See [`../LICENSE`](../LICENSE), [`../NOTICE`](../NOTICE), and [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md).

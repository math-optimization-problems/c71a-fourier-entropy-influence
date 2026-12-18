# Fourier Entropy–Influence Constant Lower Bound (`C_71 > 6521851167688 / 10^12`)

The Lean development in [`lower-bound-lean/`](lower-bound-lean/) proves `Tao71a.fei_c71_verified_certificate` for constant `71a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/71a.html) (Friedgut–Kalai Fourier Entropy–Influence conjecture):

1. Parseval's identity and the spectral-to-combinatorial total influence identity on `{-1, +1}^n`.
2. Existence of a common finite balanced monotone Boolean function `f` with `I[f] > 1` and `H[f] / (I[f] - 1) > 6521851167688 / 10^12 = 6.521851167688`.
3. Strict lower bounds `C > 6521851167688 / 10^12` for every admissible monotone FEI constant `C` and every admissible general FEI constant `C`.

Because the common witness `f` gives a uniform strict gap `6521851167688 / 10^12 < H[f] / (I[f] - 1) <= C` for every admissible `C`, taking the infimum (with the usual extended-real convention, without assuming finiteness of `C_71` or `C_mon`) yields both `C_mon > 6.521851167688` and `C_71 > 6.521851167688`. Lean does not define `sInf` or prove `C_71 >= C_mon` directly.

This is a small incremental numerical improvement (`7e-12` above the previously recorded starred threshold `[Kaw2026-71a]`):

| Published Threshold | Reference | Status | Difference vs. `6.521851167688` |
| :--- | :--- | :--- | :--- |
| `> 6.521851167347822397` | `[Vat2026]` | Unstarred | `3.40177603e-10` |
| `> 6.52185116767*` | `[Gu2026]` | Starred (`*`) | `1.8e-11` |
| `> 6.521851167681*` | `[Kaw2026-71a]` | Starred (`*`) | `7e-12` |
| `> 6521851167688 / 10^12 = 6.521851167688` | This work | Unreviewed Lean 4.36.0 formalization | — |

Entries marked `*` indicate minimal verification status in `teorth/optimizationproblems` (not formally verified in a proof assistant). Differences reflect published threshold values rather than changes to the unknown true optimal constant.

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the proof overview and references.

## Building

```bash
cd lower-bound-lean
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build Challenge Solution
```

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files across the repository outside itself. `lower-bound-lean/SHA256SUMS.txt` covers all tracked files inside `lower-bound-lean/` outside itself.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

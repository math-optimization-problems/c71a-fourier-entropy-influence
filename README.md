# Fourier Entropy–Influence Constant Lower Bound (`C_71 > 6521851167688 / 10^12`)

End-to-end Lean 4.36.0 + Mathlib v4.36.0 formalization in [`lower-bound-lean/`](lower-bound-lean/) proving:

```
C_71 >= C_mon > 6521851167688 / 10^12 = 6.521851167688
```

via `Tao71a.fei_c71_verified_certificate` for constant `71a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/71a.html) (Friedgut–Kalai Fourier Entropy–Influence conjecture).

- Improves the previously recorded starred lower bound `[Kaw2026-71a]` (`> 6.521851167681*`) by `7 / 10^12`.
- Improves `[Gu2026]` (`> 6.52185116767*`) by `1.8e-11`.
- Improves the previously recorded unstarred lower bound `[Vat2026]` (`> 6.521851167347822397`) by `> 3.4e-10`.

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for the proof overview, baseline table, verification scope, and references.

## Building

```bash
cd lower-bound-lean
lake exe cache get
lake build Challenge Solution
```

## Integrity

`SHA256SUMS.txt` at the repository root covers all tracked files across the repository outside itself. `lower-bound-lean/SHA256SUMS.txt` covers all tracked files inside `lower-bound-lean/` outside itself.

## AI Assistance

Prepared with AI assistance.

## License

Apache License, Version 2.0. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Fourier Entropy–Influence Constant Lower Bound (`C_71 > 6521851167688 / 10^12`)

Challenge specification for `teorth/optimizationproblems` constant `71a`
(Friedgut–Kalai Fourier Entropy–Influence conjecture, for both `C_mon` and `C_71`).

Defines Boolean Fourier–Walsh coefficients (`Tao71a.fourierCoeff`), spectral
entropy (`Tao71a.specEntropy`), total influence (`Tao71a.totalInfluence`),
coordinatewise monotonicity (`Tao71a.IsMonotone`), and universal FEI constants
(`Tao71a.IsMonotoneFEIConstant`, `Tao71a.IsFEIConstant`) directly over Mathlib
(adapted from `outside-context/tao-c71-verification` at commit `6a964735`,
Apache-2.0, with threshold updated to `6521851167688 / 10^12`). States
`Tao71a.fei_c71_verified_certificate`: Parseval's identity, spectral-to-combinatorial
total influence, existence of a finite balanced monotone Boolean function with
`I[f] > 1` and `H[f] / (I[f] - 1) > 6521851167688 / 10^12`, and the resulting
lower bounds `C > 6521851167688 / 10^12` on both `C_mon` and `C_71`.
-/

@[expose] public section

namespace Tao71a

/-- Standard Boolean-to-sign encoding: `false ↦ -1`, `true ↦ +1` (order-preserving since `false ≤ true`). -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Walsh character `χ_S(x) = ∏_{i ∈ S} x_i` on `{-1, +1}^n`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

/-- Fourier–Walsh coefficient `f̂(S) = E_x[f(x) χ_S(x)]` of a Boolean function `f : {±1}^n → {±1}`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ x : Fin n → Bool, boolSign (f x) * walshChar S x

/-- Entropy summand `-c² log₂(c²)` with the standard convention `0 log₂ 0 = 0`. -/
noncomputable def entTerm (c : ℝ) : ℝ :=
  if c = 0 then 0 else -((c ^ 2) * (Real.log (c ^ 2) / Real.log 2))

/-- Fourier spectral entropy `H[f] = -∑_S f̂(S)² log₂(f̂(S)²)` (in bits). -/
noncomputable def specEntropy {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), entTerm (fourierCoeff f S)

/-- Total influence `I[f] = ∑_S |S| f̂(S)²`. -/
noncomputable def totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2

/-- Coordinatewise monotonicity of `f : {±1}^n → {±1}` (`false < true` corresponds to `-1 < +1`). -/
def IsMonotone {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y

/-- `C` is a valid universal constant for the monotone Fourier Entropy–Influence inequality. -/
def IsMonotoneFEIConstant (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), IsMonotone f → specEntropy f ≤ C * totalInfluence f

/-- `C` is a valid universal constant for the general Fourier Entropy–Influence inequality (`C_71`). -/
def IsFEIConstant (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), specEntropy f ≤ C * totalInfluence f

/-- Verified lower bound `C_71 >= C_mon > 6521851167688 / 10^12` via Parseval's identity,
    the spectral-to-combinatorial total influence identity, and a balanced monotone witness
    with `I[f] > 1` and `H[f] / (I[f] - 1) > 6521851167688 / 10^12`. -/
theorem fei_c71_verified_certificate :
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = 1) ∧
    (∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
      totalInfluence f =
        ∑ i : Fin n, (1 / (2 ^ n : ℝ)) *
          ∑ x : Fin n → Bool,
            if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0) ∧
    (∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      IsMonotone f ∧
      fourierCoeff f ∅ = 0 ∧
      1 < totalInfluence f ∧
      specEntropy f / (totalInfluence f - 1) > (6521851167688 : ℝ) / 10 ^ 12) ∧
    (∀ C : ℝ, IsMonotoneFEIConstant C → C > (6521851167688 : ℝ) / 10 ^ 12) ∧
    (∀ C : ℝ, IsFEIConstant C → C > (6521851167688 : ℝ) / 10 ^ 12) := by
  sorry

end Tao71a

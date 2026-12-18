module

/-
Copyright (c) 2026 G. Du. Licensed under the Apache License, Version 2.0.
Fourier-Walsh specification definitions adapted from whetstone-math
(GitHub: outside-context), tao-c71-verification,
commit 6a9647357c20d5b06cc299ca65d31452829062bc (Apache-2.0); see LICENSE and NOTICE.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import C71a.Round
public import C71a.CertFinal

@[expose] public section

namespace Tao71a

def boolSign (b : Bool) : ℝ := if b then 1 else -1

def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ x : Fin n → Bool, boolSign (f x) * walshChar S x

noncomputable def entTerm (c : ℝ) : ℝ :=
  if c = 0 then 0 else -((c ^ 2) * (Real.log (c ^ 2) / Real.log 2))

noncomputable def specEntropy {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), entTerm (fourierCoeff f S)

noncomputable def totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2

def IsMonotone {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i : Fin n, x i ≤ y i) → f x ≤ f y

def IsMonotoneFEIConstant (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), IsMonotone f → specEntropy f ≤ C * totalInfluence f

def IsFEIConstant (C : ℝ) : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), specEntropy f ≤ C * totalInfluence f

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
  have hC : C71a.C_REAL = (6521851167688 : ℝ) / 10 ^ 12 := by unfold C71a.C_REAL; norm_num
  have hw := C71a.exists_witness_of_cert C71a.env_ok C71a.closingZ_ok
    C71a.ok_ST_L C71a.ok_ST_H C71a.branchL_ok C71a.branchH_ok
  rw [hC] at hw
  have hfc : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)),
      C71a.fourierCoeffOn f S = fourierCoeff f S := fun f S => by
    unfold C71a.fourierCoeffOn C71a.fourierCoeffReal fourierCoeff
      C71a.walshCharOn walshChar C71a.boolSign boolSign
    rw [Fintype.card_fin]
  refine ⟨fun n f => by simpa only [hfc] using C71a.parseval_bool_on f,
    fun n f => by
      have h := C71a.totalInfluenceOn_eq_sum_coordInfluenceOn f
      unfold C71a.totalInfluenceOn C71a.coordInfluenceOn at h
      unfold totalInfluence
      simpa only [hfc, Fintype.card_fin] using h,
    hw, ?_, ?_⟩
  · intro C hCm
    obtain ⟨n, f, hm, hbal, hI, hrat⟩ := hw
    exact lt_of_lt_of_le hrat (C71a.odonnell_tan_lower_bound hm hbal hI hCm)
  · intro C hCfe
    obtain ⟨n, f, hm, hbal, hI, hrat⟩ := hw
    exact lt_of_lt_of_le hrat (C71a.odonnell_tan_lower_bound hm hbal hI fun n f _ => hCfe n f)

end Tao71a

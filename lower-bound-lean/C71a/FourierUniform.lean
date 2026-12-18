module

/-
Adapted from whetstone-math (GitHub: outside-context), tao-c71-verification,
commit 6a9647357c20d5b06cc299ca65d31452829062bc.
Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE).
Modified by G. Du, 2026, for Lean 4.36.0 and the C71a development.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace C71a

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


def walshCharOn {α : Type*} (S : Finset α) (x : α → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

noncomputable def fourierCoeffReal {α : Type*} [Fintype α] [DecidableEq α]
    (F : (α → Bool) → ℝ) (S : Finset α) : ℝ :=
  (1 / (2 ^ Fintype.card α : ℝ)) * ∑ x : α → Bool, F x * walshCharOn S x

noncomputable def fourierCoeffOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) (S : Finset α) : ℝ :=
  fourierCoeffReal (fun x => boolSign (f x)) S

noncomputable def specEntropyReal {α : Type*} [Fintype α] [DecidableEq α]
    (F : (α → Bool) → ℝ) : ℝ :=
  ∑ S : Finset α, entTerm (fourierCoeffReal F S)

noncomputable def specEntropyOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) : ℝ :=
  specEntropyReal (fun x => boolSign (f x))

noncomputable def totalInfluenceOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) : ℝ :=
  ∑ S : Finset α, (S.card : ℝ) * (fourierCoeffOn f S) ^ 2

noncomputable def coordInfluenceOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) (i : α) : ℝ :=
  (1 / (2 ^ Fintype.card α : ℝ)) *
    ∑ x : α → Bool, if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0

def IsMonotoneOn {α : Type*} (f : (α → Bool) → Bool) : Prop :=
  ∀ x y : α → Bool, (∀ i : α, x i ≤ y i) → f x ≤ f y

lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

lemma boolSign_sub_sq_eq (a b : Bool) :
    ((boolSign a - boolSign b) / 2) ^ 2 = if a ≠ b then (1 : ℝ) else 0 := by
  cases a <;> cases b <;> norm_num [boolSign]

lemma two_pow_card_ne_zero (α : Type*) [Fintype α] :
    (2 ^ Fintype.card α : ℝ) ≠ 0 := by
  positivity

lemma card_bool_fun (α : Type*) [Fintype α] [DecidableEq α] :
    (Fintype.card (α → Bool) : ℝ) = (2 ^ Fintype.card α : ℝ) := by
  simp

lemma walshCharOn_empty {α : Type*} (x : α → Bool) :
    walshCharOn (∅ : Finset α) x = 1 := by
  simp [walshCharOn]

lemma walshCharOn_singleton {α : Type*} (i : α) (x : α → Bool) :
    walshCharOn ({i} : Finset α) x = boolSign (x i) := by
  simp [walshCharOn]

lemma walshCharOn_update_not {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α → Bool) (i : α) :
    walshCharOn S (Function.update x i (!x i)) = (if i ∈ S then -1 else 1) * walshCharOn S x := by
  unfold walshCharOn
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
    simp only [Function.update_self, boolSign_not]
    have hrest : ∏ j ∈ S.erase i, boolSign (Function.update x i (!x i) j) =
        ∏ j ∈ S.erase i, boolSign (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]; ring
  · simp only [hi, ↓reduceIte, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hne]

def flipBitEquiv {α : Type*} [DecidableEq α] (i : α) : (α → Bool) ≃ (α → Bool) where
  toFun x := Function.update x i (!x i)
  invFun x := Function.update x i (!x i)
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma sum_walshCharOn {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ x : α → Bool, walshCharOn S x = if S = ∅ then (2 ^ Fintype.card α : ℝ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [walshCharOn]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg : ∑ x : α → Bool, walshCharOn S x = -(∑ x : α → Bool, walshCharOn S x) := by
      conv_lhs => rw [← Equiv.sum_comp (flipBitEquiv i)]
      simp only [flipBitEquiv, Equiv.coe_fn_mk, walshCharOn_update_not, hi, ↓reduceIte,
        neg_one_mul, Finset.sum_neg_distrib]
    linarith

lemma sum_walshCharOn_mul_right {α : Type*} [Fintype α] [DecidableEq α]
    (x y : α → Bool) :
    ∑ S : Finset α, walshCharOn S x * walshCharOn S y =
      if x = y then (2 ^ Fintype.card α : ℝ) else 0 := by
  have h1 : ∀ S : Finset α,
      walshCharOn S x * walshCharOn S y = ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) := by
    intro S; simp [walshCharOn, Finset.prod_mul_distrib]
  simp_rw [h1]
  have hprod : ∑ S : Finset α, ∏ i ∈ S, (boolSign (x i) * boolSign (y i)) =
      ∏ i : α, (1 + boolSign (x i) * boolSign (y i)) := by
    have hfa := Fintype.prod_add (fun _ : α => (1 : ℝ)) (fun i : α => boolSign (x i) * boolSign (y i))
    rw [hfa]
    let eCompl : Finset α ≃ Finset α := {
      toFun := fun S => Sᶜ
      invFun := fun S => Sᶜ
      left_inv := fun S => compl_compl S
      right_inv := fun S => compl_compl S
    }
    rw [← Equiv.sum_comp eCompl]
    apply Finset.sum_congr rfl; intro S _
    simp [eCompl]
  rw [hprod]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, boolSign_mul_self]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hne : ∃ i : α, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hxi : x i <;> cases hyi : y i <;> simp_all [boolSign]

lemma fourierCoeffReal_add {α : Type*} [Fintype α] [DecidableEq α]
    (F G : (α → Bool) → ℝ) (S : Finset α) :
    fourierCoeffReal (fun x => F x + G x) S = fourierCoeffReal F S + fourierCoeffReal G S := by
  simp only [fourierCoeffReal, add_mul, Finset.sum_add_distrib, mul_add]

lemma fourierCoeffReal_sub {α : Type*} [Fintype α] [DecidableEq α]
    (F G : (α → Bool) → ℝ) (S : Finset α) :
    fourierCoeffReal (fun x => F x - G x) S = fourierCoeffReal F S - fourierCoeffReal G S := by
  simp only [fourierCoeffReal, sub_mul, Finset.sum_sub_distrib, mul_sub]

lemma fourierCoeffReal_smul {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (F : (α → Bool) → ℝ) (S : Finset α) :
    fourierCoeffReal (fun x => c * F x) S = c * fourierCoeffReal F S := by
  simp only [fourierCoeffReal, mul_assoc, ← Finset.mul_sum]
  ring

lemma fourierCoeffReal_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (F : ι → (α → Bool) → ℝ) (S : Finset α) :
    fourierCoeffReal (fun x => ∑ j ∈ s, F j x) S = ∑ j ∈ s, fourierCoeffReal (F j) S := by
  simp only [fourierCoeffReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma fourier_inversion {α : Type*} [Fintype α] [DecidableEq α]
    (F : (α → Bool) → ℝ) (x : α → Bool) :
    ∑ S : Finset α, fourierCoeffReal F S * walshCharOn S x = F x := by
  simp only [fourierCoeffReal]
  have h1 : ∑ S : Finset α, ((1 / (2 ^ Fintype.card α : ℝ)) *
      ∑ y : α → Bool, F y * walshCharOn S y) * walshCharOn S x =
      (1 / (2 ^ Fintype.card α : ℝ)) *
      ∑ y : α → Bool, F y * ∑ S : Finset α, walshCharOn S y * walshCharOn S x := by
    calc ∑ S : Finset α, ((1 / (2 ^ Fintype.card α : ℝ)) *
          ∑ y : α → Bool, F y * walshCharOn S y) * walshCharOn S x
        = (1 / (2 ^ Fintype.card α : ℝ)) *
          ∑ S : Finset α, ∑ y : α → Bool, F y * (walshCharOn S y * walshCharOn S x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro S _
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _; ring
      _ = (1 / (2 ^ Fintype.card α : ℝ)) *
          ∑ y : α → Bool, F y * ∑ S : Finset α, walshCharOn S y * walshCharOn S x := by
            congr 1; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]
  rw [h1]
  simp_rw [sum_walshCharOn_mul_right]
  have h2 : ∑ y : α → Bool, F y * (if y = x then (2 ^ Fintype.card α : ℝ) else 0) =
      F x * (2 ^ Fintype.card α : ℝ) := by
    simp
  rw [h2]
  have hne := two_pow_card_ne_zero α
  field_simp

lemma plancherel {α : Type*} [Fintype α] [DecidableEq α]
    (F G : (α → Bool) → ℝ) :
    ∑ S : Finset α, fourierCoeffReal F S * fourierCoeffReal G S =
      (1 / (2 ^ Fintype.card α : ℝ)) * ∑ x : α → Bool, F x * G x := by
  have h1 : ∑ S : Finset α, fourierCoeffReal F S * fourierCoeffReal G S =
      (1 / (2 ^ Fintype.card α : ℝ)) *
      ∑ x : α → Bool, (∑ S : Finset α, fourierCoeffReal F S * walshCharOn S x) * G x := by
    calc ∑ S : Finset α, fourierCoeffReal F S * fourierCoeffReal G S
        = ∑ S : Finset α, (1 / (2 ^ Fintype.card α : ℝ)) *
            ∑ x : α → Bool, fourierCoeffReal F S * walshCharOn S x * G x := by
            apply Finset.sum_congr rfl; intro S _
            unfold fourierCoeffReal
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; ring
      _ = (1 / (2 ^ Fintype.card α : ℝ)) *
            ∑ S : Finset α, ∑ x : α → Bool, fourierCoeffReal F S * walshCharOn S x * G x := by
            rw [← Finset.mul_sum]
      _ = (1 / (2 ^ Fintype.card α : ℝ)) *
            ∑ x : α → Bool, (∑ S : Finset α, fourierCoeffReal F S * walshCharOn S x) * G x := by
            congr 1; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _; rw [Finset.sum_mul]
  rw [h1]
  simp_rw [fourier_inversion]

lemma parseval_bool_on {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) :
    ∑ S : Finset α, (fourierCoeffOn f S) ^ 2 = 1 := by
  have hp := plancherel (fun x => boolSign (f x)) (fun x => boolSign (f x))
  simp_rw [sq, fourierCoeffOn]
  rw [hp]
  simp_rw [boolSign_mul_self]
  simp

lemma coordInfluenceOn_eq_sum_sq {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) (i : α) :
    coordInfluenceOn f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => i ∈ S), (fourierCoeffOn f S) ^ 2 := by
  let D : (α → Bool) → ℝ := fun x => (boolSign (f x) - boolSign (f (Function.update x i (!x i)))) / 2
  have hDsq : ∀ x : α → Bool, D x * D x =
      if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0 := by
    intro x; rw [← sq]; exact boolSign_sub_sq_eq _ _
  have hDhat : ∀ S : Finset α,
      fourierCoeffReal D S = if i ∈ S then fourierCoeffOn f S else 0 := by
    intro S
    have hflip : fourierCoeffReal (fun x => boolSign (f (Function.update x i (!x i)))) S =
        (if i ∈ S then -1 else 1) * fourierCoeffOn f S := by
      simp only [fourierCoeffReal, fourierCoeffOn]
      conv_lhs =>
        arg 2
        rw [← Equiv.sum_comp (flipBitEquiv i)]
      simp only [flipBitEquiv, Equiv.coe_fn_mk]
      have hinv : ∀ x : α → Bool,
          Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i) i)) = x := by
        intro x; exact (flipBitEquiv i).left_inv x
      simp_rw [hinv, walshCharOn_update_not]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    have hDeq : D = fun x => (1 / 2 : ℝ) * (boolSign (f x) - boolSign (f (Function.update x i (!x i)))) := by
      funext x; simp [D]; ring
    rw [hDeq, fourierCoeffReal_smul, fourierCoeffReal_sub, hflip]
    change (1 / 2 : ℝ) * (fourierCoeffOn f S - (if i ∈ S then -1 else 1) * fourierCoeffOn f S) = _
    by_cases hi : i ∈ S
    · simp [hi]; ring
    · simp [hi]
  have hp := plancherel D D
  simp_rw [hDsq] at hp
  change (1 / (2 ^ Fintype.card α : ℝ)) * _ = _
  rw [← hp]
  simp_rw [hDhat]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro S _
  by_cases hi : i ∈ S <;> simp [hi, sq]

lemma totalInfluenceOn_eq_sum_coordInfluenceOn {α : Type*} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) :
    totalInfluenceOn f = ∑ i : α, coordInfluenceOn f i := by
  simp_rw [coordInfluenceOn_eq_sum_sq, Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold totalInfluenceOn
  apply Finset.sum_congr rfl; intro S _
  simp [Finset.sum_ite_mem]

lemma coordInfluenceOn_eq_fourierCoeffOn_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {f : (α → Bool) → Bool} (hm : IsMonotoneOn f) (i : α) :
    coordInfluenceOn f i = fourierCoeffOn f {i} := by
  unfold coordInfluenceOn fourierCoeffOn fourierCoeffReal
  congr 1
  have hpair : ∀ x : α → Bool,
      boolSign (f x) * boolSign (x i) +
      boolSign (f (Function.update x i (!x i))) * boolSign (!x i) =
      2 * (if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0) := by
    intro x
    cases hxi : x i
    · have hle : f x ≤ f (Function.update x i (!x i)) := by
        apply hm
        intro j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update_of_ne hj]
      cases hfx : f x <;> cases hfy : f (Function.update x i (!x i)) <;>
        simp_all [boolSign] <;> norm_num
      exact absurd hle (by decide)
    · have hle : f (Function.update x i (!x i)) ≤ f x := by
        apply hm
        intro j
        by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update_of_ne hj]
      cases hfx : f x <;> cases hfy : f (Function.update x i (!x i)) <;>
        simp_all [boolSign] <;> norm_num
      exact absurd hle (by decide)
  have hsum_flip : ∑ x : α → Bool, boolSign (f x) * boolSign (x i) =
      ∑ x : α → Bool, boolSign (f (Function.update x i (!x i))) * boolSign (!x i) := by
    conv_lhs => rw [← Equiv.sum_comp (flipBitEquiv i)]
    apply Finset.sum_congr rfl; intro x _
    simp [flipBitEquiv]
  have h2 : 2 * ∑ x : α → Bool, boolSign (f x) * walshCharOn {i} x =
      2 * ∑ x : α → Bool, if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0 := by
    simp_rw [walshCharOn_singleton]
    calc 2 * ∑ x : α → Bool, boolSign (f x) * boolSign (x i)
        = (∑ x : α → Bool, boolSign (f x) * boolSign (x i)) +
          (∑ x : α → Bool, boolSign (f (Function.update x i (!x i))) * boolSign (!x i)) := by
            rw [← hsum_flip]; ring
      _ = ∑ x : α → Bool, (boolSign (f x) * boolSign (x i) +
            boolSign (f (Function.update x i (!x i))) * boolSign (!x i)) := by
            rw [Finset.sum_add_distrib]
      _ = ∑ x : α → Bool, 2 * (if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro x _; exact hpair x
      _ = 2 * ∑ x : α → Bool, if f x ≠ f (Function.update x i (!x i)) then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
  linarith


noncomputable def entH (p : ℝ) : ℝ :=
  if p = 0 then 0 else -(p * (Real.log p / Real.log 2))

lemma entTerm_eq_entH (c : ℝ) : entTerm c = entH (c ^ 2) := by
  unfold entTerm entH
  by_cases hc : c = 0
  · simp [hc]
  · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    simp [hc, hc2]

lemma entH_zero : entH 0 = 0 := by
  simp [entH]

lemma entH_one : entH 1 = 0 := by
  simp [entH]

lemma entH_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    entH (p * q) = q * entH p + p * entH q := by
  by_cases hp0 : p = 0
  · subst hp0; simp [entH]
  · by_cases hq0 : q = 0
    · subst hq0; simp [entH]
    · have hpq0 : p * q ≠ 0 := mul_ne_zero hp0 hq0
      simp only [entH, hp0, hq0, hpq0, ↓reduceIte]
      rw [Real.log_mul hp0 hq0]
      ring

lemma entH_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    entH (∏ i ∈ s, p i) = ∑ i ∈ s, entH (p i) * ∏ j ∈ s.erase i, p j := by
  induction s using Finset.induction_on with
  | empty => simp [entH_one]
  | @insert a s ha ih =>
    have hpa : 0 ≤ p a := hp a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, 0 ≤ p i := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, p i := Finset.prod_nonneg hps
    rw [Finset.prod_insert ha, entH_mul hpa hprod_nn, ih hps]
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    rw [Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring


def transportBool {α β : Type*} (e : α ≃ β) (f : (α → Bool) → Bool) : (β → Bool) → Bool :=
  fun y => f (y ∘ e)

def finsetMapEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun S := S.map e.toEmbedding
  invFun T := T.map e.symm.toEmbedding
  left_inv S := by ext a; simp
  right_inv T := by ext b; simp

lemma isMonotoneOn_transportBool {α β : Type*} (e : α ≃ β) (f : (α → Bool) → Bool) :
    IsMonotoneOn (transportBool e f) ↔ IsMonotoneOn f := by
  constructor
  · intro h x y hxy
    have := h (x ∘ e.symm) (y ∘ e.symm) (fun b => hxy (e.symm b))
    have hx : (x ∘ e.symm) ∘ e = x := by funext a; simp
    have hy : (y ∘ e.symm) ∘ e = y := by funext a; simp
    simpa [transportBool, hx, hy] using this
  · intro h x y hxy
    exact h (x ∘ e) (y ∘ e) (fun a => hxy (e a))

lemma walshCharOn_map {α β : Type*} (e : α ≃ β) (S : Finset α) (y : β → Bool) :
    walshCharOn (S.map e.toEmbedding) y = walshCharOn S (y ∘ e) := by
  simp [walshCharOn, Finset.prod_map]

lemma fourierCoeffOn_transportBool {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f : (α → Bool) → Bool) (S : Finset α) :
    fourierCoeffOn (transportBool e f) (S.map e.toEmbedding) = fourierCoeffOn f S := by
  unfold fourierCoeffOn fourierCoeffReal transportBool
  rw [Fintype.card_congr e]
  congr 1
  let eFun : (β → Bool) ≃ (α → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp eFun.symm]
  apply Finset.sum_congr rfl; intro x _
  have hcomp : (eFun.symm x) ∘ e = x := by
    funext a; simp [eFun, Equiv.arrowCongr]
  dsimp only
  rw [walshCharOn_map, hcomp]

lemma fourierCoeffOn_transportBool_empty {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f : (α → Bool) → Bool) :
    fourierCoeffOn (transportBool e f) ∅ = fourierCoeffOn f ∅ := by
  simpa using fourierCoeffOn_transportBool e f ∅

lemma specEntropyOn_transportBool {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f : (α → Bool) → Bool) :
    specEntropyOn (transportBool e f) = specEntropyOn f := by
  unfold specEntropyOn specEntropyReal
  rw [← Equiv.sum_comp (finsetMapEquiv e)]
  apply Finset.sum_congr rfl; intro S _
  exact congrArg entTerm (fourierCoeffOn_transportBool e f S)

lemma totalInfluenceOn_transportBool {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f : (α → Bool) → Bool) :
    totalInfluenceOn (transportBool e f) = totalInfluenceOn f := by
  unfold totalInfluenceOn
  rw [← Equiv.sum_comp (finsetMapEquiv e)]
  apply Finset.sum_congr rfl; intro S _
  simp only [finsetMapEquiv, Equiv.coe_fn_mk, Finset.card_map]
  exact congrArg (fun c => (S.card : ℝ) * c ^ 2) (fourierCoeffOn_transportBool e f S)

lemma coordInfluenceOn_transportBool {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f : (α → Bool) → Bool) (i : α) :
    coordInfluenceOn (transportBool e f) (e i) = coordInfluenceOn f i := by
  rw [coordInfluenceOn_eq_sum_sq, coordInfluenceOn_eq_sum_sq]
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (finsetMapEquiv e)]
  apply Finset.sum_congr rfl; intro S _
  have hmem : e i ∈ finsetMapEquiv e S ↔ i ∈ S := by
    simp [finsetMapEquiv]
  simp only [hmem]
  split_ifs
  · exact congrArg (fun c => c ^ 2) (fourierCoeffOn_transportBool e f S)
  · rfl


def blockCompose {α β : Type*} (f : (α → Bool) → Bool) (g : (β → Bool) → Bool) :
    (α × β → Bool) → Bool :=
  fun z => f (fun a => g (fun b => z (a, b)))

lemma isMonotoneOn_blockCompose {α β : Type*}
    {f : (α → Bool) → Bool} {g : (β → Bool) → Bool}
    (hf : IsMonotoneOn f) (hg : IsMonotoneOn g) :
    IsMonotoneOn (blockCompose f g) := by
  intro z1 z2 hz
  exact hf _ _ (fun a => hg _ _ (fun b => hz (a, b)))

def finsetProdEquiv {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] :
    Finset (α × β) ≃ (α → Finset β) where
  toFun S a := (S.filter (fun p => p.1 = a)).image Prod.snd
  invFun T := Finset.univ.biUnion (fun a => (T a).map ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩)
  left_inv S := by
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a1, b1, ⟨⟨a2, b2⟩, ⟨hmem, rfl⟩, rfl⟩, h⟩
      have hp := Prod.mk.inj h
      cases hp.1; cases hp.2; exact hmem
    · intro hmem; exact ⟨a, b, ⟨(a, b), ⟨hmem, rfl⟩, rfl⟩, rfl⟩
  right_inv T := by
    funext a; ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_map]
    constructor
    · rintro ⟨⟨a1, b1⟩, ⟨⟨a2, b2, hb2, h⟩, rfl⟩, rfl⟩
      have hp := Prod.mk.inj h
      cases hp.1; cases hp.2; exact hb2
    · intro hb; exact ⟨(a, b), ⟨⟨a, b, hb, rfl⟩, rfl⟩, rfl⟩

lemma card_finsetProdEquiv_symm {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (T : α → Finset β) :
    (finsetProdEquiv.symm T).card = ∑ a : α, (T a).card := by
  unfold finsetProdEquiv
  simp only [Equiv.coe_fn_symm_mk]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl; intro a _; simp
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨b1, _, rfl⟩ := hp1
    obtain ⟨b2, _, h⟩ := hp2
    exact hne (Prod.mk.inj h).1.symm

lemma walshCharOn_finsetProdEquiv_symm {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (T : α → Finset β) (z : α × β → Bool) :
    walshCharOn (finsetProdEquiv.symm T) z = ∏ a : α, walshCharOn (T a) (fun b => z (a, b)) := by
  unfold walshCharOn finsetProdEquiv
  simp only [Equiv.coe_fn_symm_mk]
  rw [Finset.prod_biUnion]
  · apply Finset.prod_congr rfl; intro a _
    rw [Finset.prod_map]; rfl
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    obtain ⟨b1, _, rfl⟩ := hp1
    obtain ⟨b2, _, h⟩ := hp2
    exact hne (Prod.mk.inj h).1.symm

def suppFinset {α β : Type*} [Fintype α] [DecidableEq β] (T : α → Finset β) : Finset α :=
  Finset.univ.filter (fun a : α => T a ≠ ∅)

lemma fourierCoeffOn_blockCompose {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : (α → Bool) → Bool) {g : (β → Bool) → Bool}
    (hg_bal : fourierCoeffOn g ∅ = 0) (T : α → Finset β) :
    fourierCoeffOn (blockCompose f g) (finsetProdEquiv.symm T) =
      fourierCoeffOn f (suppFinset T) * ∏ a ∈ suppFinset T, fourierCoeffOn g (T a) := by
  conv_lhs => unfold fourierCoeffOn fourierCoeffReal blockCompose
  have hcard : (2 ^ Fintype.card (α × β) : ℝ) = ((2 ^ Fintype.card β : ℝ)) ^ Fintype.card α := by
    rw [Fintype.card_prod, mul_comm, pow_mul]
  rw [hcard]
  rw [← Equiv.sum_comp (Equiv.curry α β Bool).symm]
  have hinner : ∀ z : α → β → Bool,
      boolSign (f (fun a => g (fun b => ((Equiv.curry α β Bool).symm z) (a, b)))) *
        walshCharOn (finsetProdEquiv.symm T) ((Equiv.curry α β Bool).symm z) =
      ∑ A : Finset α, fourierCoeffOn f A *
        ∏ a : α, (if a ∈ A then boolSign (g (z a)) else 1) * walshCharOn (T a) (z a) := by
    intro z
    rw [walshCharOn_finsetProdEquiv_symm]
    have hinv := fourier_inversion (fun x => boolSign (f x)) (fun a => g (z a))
    change boolSign (f (fun a => g (z a))) * (∏ a : α, walshCharOn (T a) (z a)) = _
    rw [← hinv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro A _
    rw [mul_assoc]
    congr 1
    have hch : walshCharOn A (fun a => g (z a)) = ∏ a : α, if a ∈ A then boolSign (g (z a)) else 1 := by
      unfold walshCharOn
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hch, ← Finset.prod_mul_distrib]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ A : Finset α,
      (1 / ((2 ^ Fintype.card β : ℝ)) ^ Fintype.card α) *
        ∑ z : α → β → Bool, fourierCoeffOn f A *
          ∏ a : α, (if a ∈ A then boolSign (g (z a)) else 1) * walshCharOn (T a) (z a) =
      if A = suppFinset T then
        fourierCoeffOn f (suppFinset T) * ∏ a ∈ suppFinset T, fourierCoeffOn g (T a)
      else 0 := by
    intro A
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun a : α => fun y : β → Bool =>
      (if a ∈ A then boolSign (g y) else 1) * walshCharOn (T a) y)]
    have hpow : (1 / ((2 ^ Fintype.card β : ℝ)) ^ Fintype.card α) =
        ∏ _a : α, (1 / (2 ^ Fintype.card β : ℝ)) := by
      simp [one_div]
    rw [mul_left_comm, hpow, ← Finset.prod_mul_distrib]
    have hfactor : ∀ a : α,
        (1 / (2 ^ Fintype.card β : ℝ)) *
          ∑ y : β → Bool, (if a ∈ A then boolSign (g y) else 1) * walshCharOn (T a) y =
        if a ∈ A then fourierCoeffOn g (T a) else (if T a = ∅ then 1 else 0) := by
      intro a
      by_cases ha : a ∈ A
      · simp only [ha, ↓reduceIte]; rfl
      · simp only [ha, ↓reduceIte, one_mul, sum_walshCharOn]
        split_ifs
        · field_simp [two_pow_card_ne_zero β]
        · ring
    simp_rw [hfactor]
    by_cases hA : A = suppFinset T
    · subst hA
      simp only [↓reduceIte]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : α => a ∈ suppFinset T)]
      have h1 : ∏ a ∈ Finset.univ.filter (fun a => a ∈ suppFinset T),
          (if a ∈ suppFinset T then fourierCoeffOn g (T a) else if T a = ∅ then 1 else 0) =
          ∏ a ∈ suppFinset T, fourierCoeffOn g (T a) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        apply Finset.prod_congr rfl; intro a ha; simp [ha]
      have h2 : ∏ a ∈ Finset.univ.filter (fun a => a ∉ suppFinset T),
          (if a ∈ suppFinset T then fourierCoeffOn g (T a) else if T a = ∅ then 1 else 0) = 1 := by
        apply Finset.prod_eq_one; intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, suppFinset, not_not] at ha
        have hnot : a ∉ suppFinset T := by simp [suppFinset, ha]
        simp [hnot, ha]
      rw [h1, h2, mul_one]
    · simp only [hA, ↓reduceIte]
      have hdiff : ∃ a : α, (a ∈ A ∧ T a = ∅) ∨ (a ∉ A ∧ T a ≠ ∅) := by
        by_contra hall; push Not at hall
        apply hA; ext a
        simp only [suppFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ha => Finset.nonempty_iff_ne_empty.mp ((hall a).1 ha),
          fun hne => Classical.byContradiction (fun hna => hne ((hall a).2 hna))⟩
      obtain ⟨a, ha⟩ := hdiff
      have hzero : (if a ∈ A then fourierCoeffOn g (T a) else if T a = ∅ then 1 else 0) = 0 := by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2, hg_bal]
        · simp [h1, h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero, mul_zero]
  simp_rw [hterm]
  simp

lemma balanced_blockCompose {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : (α → Bool) → Bool} {g : (β → Bool) → Bool}
    (hf_bal : fourierCoeffOn f ∅ = 0) (hg_bal : fourierCoeffOn g ∅ = 0) :
    fourierCoeffOn (blockCompose f g) ∅ = 0 := by
  have hempty : (∅ : Finset (α × β)) = finsetProdEquiv.symm (fun _ => ∅) := by
    ext p; simp [finsetProdEquiv]
  rw [hempty, fourierCoeffOn_blockCompose f hg_bal]
  have hsupp : suppFinset (fun _ : α => (∅ : Finset β)) = ∅ := by
    ext a; simp [suppFinset]
  rw [hsupp, hf_bal, zero_mul]

lemma sum_fiber_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (φ : Finset β → ℝ) (hφ0 : φ ∅ = 0) :
    ∑ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
      ∏ a ∈ A, φ (T a) = (∑ B : Finset β, φ B) ^ A.card := by
  let S_ne : Finset (Finset β) := Finset.univ.filter (fun B : Finset β => B ≠ ∅)
  let e : {T : α → Finset β // suppFinset T = A} ≃ (A → {B : Finset β // B ≠ ∅}) := {
    toFun := fun ⟨T, hT⟩ a => ⟨T a.1, by
      have ha : a.1 ∈ suppFinset T := hT ▸ a.2
      simpa [suppFinset] using ha⟩
    invFun := fun F => ⟨fun a => if ha : a ∈ A then (F ⟨a, ha⟩).1 else ∅, by
      ext a
      by_cases ha : a ∈ A
      · simp [suppFinset, ha, (F ⟨a, ha⟩).2]
      · simp [suppFinset, ha]⟩
    left_inv := fun ⟨T, hT⟩ => by
      apply Subtype.ext; funext a
      by_cases ha : a ∈ A
      · simp [ha]
      · simp only [ha, ↓reduceDIte]
        have : a ∉ suppFinset T := hT ▸ ha
        exact (by simpa [suppFinset] using this : T a = ∅).symm
    right_inv := fun F => by
      funext ⟨a, ha⟩
      apply Subtype.ext; simp [ha]
  }
  have h1 : ∑ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
      ∏ a ∈ A, φ (T a) =
      ∑ T : {T : α → Finset β // suppFinset T = A}, ∏ a : A, φ (T.1 a.1) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun T : α → Finset β => suppFinset T = A))
      (fun T => ∏ a ∈ A, φ (T a))]
    let eSub : {T // T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A)} ≃
        {T : α → Finset β // suppFinset T = A} :=
      Equiv.subtypeEquivRight (by intro T; simp)
    rw [← Equiv.sum_comp eSub.symm]
    apply Finset.sum_congr rfl; intro T _
    exact (Finset.prod_coe_sort A (fun a => φ (T.1 a))).symm
  rw [h1, ← Equiv.sum_comp e.symm]
  have h2 : ∑ F : A → {B : Finset β // B ≠ ∅}, ∏ a : A, φ ((e.symm F).1 a.1) =
      ∑ F : A → {B : Finset β // B ≠ ∅}, ∏ a : A, φ (F a).1 := by
    apply Finset.sum_congr rfl; intro F _
    apply Finset.prod_congr rfl; intro a _
    simp [e, a.2]
  rw [h2, ← Fintype.prod_sum (fun _ : A => fun B : {B : Finset β // B ≠ ∅} => φ B.1)]
  have hsum_ne : ∑ B : {B : Finset β // B ≠ ∅}, φ B.1 = ∑ B : Finset β, φ B := by
    let eB : {B // B ∈ S_ne} ≃ {B : Finset β // B ≠ ∅} :=
      Equiv.subtypeEquivRight (by intro B; simp [S_ne])
    rw [← Equiv.sum_comp eB]
    change ∑ B : S_ne, φ B.1 = _
    rw [Finset.sum_coe_sort S_ne φ, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro B _
    by_cases hB : B = ∅
    · subst hB; simp [hφ0]
    · simp [hB]
  simp_rw [hsum_ne]
  simp

lemma sum_fiber_sum_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (φ ψ : Finset β → ℝ) (hφ0 : φ ∅ = 0) (hψ0 : ψ ∅ = 0)
    (hφ1 : ∑ B : Finset β, φ B = 1) :
    ∑ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
      ∑ a ∈ A, ψ (T a) * ∏ a' ∈ A.erase a, φ (T a') =
      (A.card : ℝ) * ∑ B : Finset β, ψ B := by
  let S_ne : Finset (Finset β) := Finset.univ.filter (fun B : Finset β => B ≠ ∅)
  let e : {T : α → Finset β // suppFinset T = A} ≃ (A → {B : Finset β // B ≠ ∅}) := {
    toFun := fun ⟨T, hT⟩ a => ⟨T a.1, by
      have ha : a.1 ∈ suppFinset T := hT ▸ a.2
      simpa [suppFinset] using ha⟩
    invFun := fun F => ⟨fun a => if ha : a ∈ A then (F ⟨a, ha⟩).1 else ∅, by
      ext a
      by_cases ha : a ∈ A
      · simp [suppFinset, ha, (F ⟨a, ha⟩).2]
      · simp [suppFinset, ha]⟩
    left_inv := fun ⟨T, hT⟩ => by
      apply Subtype.ext; funext a
      by_cases ha : a ∈ A
      · simp [ha]
      · simp only [ha, ↓reduceDIte]
        have : a ∉ suppFinset T := hT ▸ ha
        exact (by simpa [suppFinset] using this : T a = ∅).symm
    right_inv := fun F => by
      funext ⟨a, ha⟩
      apply Subtype.ext; simp [ha]
  }
  rw [Finset.sum_comm]
  have hsingle : ∀ a ∈ A,
      ∑ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
        ψ (T a) * ∏ a' ∈ A.erase a, φ (T a') =
      ∑ B : Finset β, ψ B := by
    intro a ha
    have h1 : ∑ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
        ψ (T a) * ∏ a' ∈ A.erase a, φ (T a') =
        ∑ T : {T : α → Finset β // suppFinset T = A},
          ∏ x : A, (if x.1 = a then ψ (T.1 x.1) else φ (T.1 x.1)) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun T : α → Finset β => suppFinset T = A))
        (fun T => ψ (T a) * ∏ a' ∈ A.erase a, φ (T a'))]
      let eSub : {T // T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A)} ≃
          {T : α → Finset β // suppFinset T = A} :=
        Equiv.subtypeEquivRight (by intro T; simp)
      rw [← Equiv.sum_comp eSub.symm]
      apply Finset.sum_congr rfl; intro T _
      have heval : (eSub.symm T).1 = T.1 := rfl
      rw [heval, Finset.prod_coe_sort A (fun x => if x = a then ψ (T.1 x) else φ (T.1 x))]
      rw [← Finset.mul_prod_erase A _ ha]
      simp only [↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl; intro x hx
      simp [Finset.ne_of_mem_erase hx]
    rw [h1, ← Equiv.sum_comp e.symm]
    have h2 : ∑ F : A → {B : Finset β // B ≠ ∅},
        ∏ x : A, (if x.1 = a then ψ ((e.symm F).1 x.1) else φ ((e.symm F).1 x.1)) =
        ∑ F : A → {B : Finset β // B ≠ ∅},
        ∏ x : A, (if x.1 = a then ψ (F x).1 else φ (F x).1) := by
      apply Finset.sum_congr rfl; intro F _
      apply Finset.prod_congr rfl; intro x _
      simp [e, x.2]
    rw [h2, ← Fintype.prod_sum (fun x : A => fun B : {B : Finset β // B ≠ ∅} =>
      if x.1 = a then ψ B.1 else φ B.1)]
    have hsum_ne : ∀ (f0 : Finset β → ℝ), f0 ∅ = 0 →
        ∑ B : {B : Finset β // B ≠ ∅}, f0 B.1 = ∑ B : Finset β, f0 B := by
      intro f0 hf0
      let eB : {B // B ∈ S_ne} ≃ {B : Finset β // B ≠ ∅} :=
        Equiv.subtypeEquivRight (by intro B; simp [S_ne])
      rw [← Equiv.sum_comp eB]
      change ∑ B : S_ne, f0 B.1 = _
      rw [Finset.sum_coe_sort S_ne f0, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro B _
      by_cases hB : B = ∅
      · subst hB; simp [hf0]
      · simp [hB]
    have hprod_eval : ∏ x : A, ∑ B : {B : Finset β // B ≠ ∅},
        (if x.1 = a then ψ B.1 else φ B.1) =
        ∏ x : A, (if x.1 = a then ∑ B : Finset β, ψ B else 1) := by
      apply Finset.prod_congr rfl; intro x _
      by_cases hx : x.1 = a
      · simp only [hx, ↓reduceIte]; exact hsum_ne ψ hψ0
      · simp only [hx, ↓reduceIte]; rw [hsum_ne φ hφ0, hφ1]
    rw [hprod_eval]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨a, ha⟩ : A))]
    simp only [↓reduceIte]
    have hrest : ∏ x ∈ Finset.univ.erase (⟨a, ha⟩ : A),
        (if x.1 = a then ∑ B : Finset β, ψ B else 1) = 1 := by
      apply Finset.prod_eq_one; intro x hx
      have hne : x.1 ≠ a := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
      simp [hne]
    rw [hrest, mul_one]
  rw [Finset.sum_congr rfl hsingle]
  simp

lemma totalInfluenceOn_blockCompose {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : (α → Bool) → Bool) {g : (β → Bool) → Bool}
    (hg_bal : fourierCoeffOn g ∅ = 0) :
    totalInfluenceOn (blockCompose f g) = totalInfluenceOn f * totalInfluenceOn g := by
  unfold totalInfluenceOn
  rw [← Equiv.sum_comp finsetProdEquiv.symm]
  simp_rw [card_finsetProdEquiv_symm, fourierCoeffOn_blockCompose f hg_bal]
  rw [← Finset.sum_fiberwise_of_maps_to (g := suppFinset) (t := Finset.univ) (by intro _ _; simp)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro A _
  have hinner : ∀ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
      ((∑ a : α, (T a).card : ℕ) : ℝ) * (fourierCoeffOn f (suppFinset T) * ∏ a ∈ suppFinset T, fourierCoeffOn g (T a)) ^ 2 =
      (fourierCoeffOn f A) ^ 2 *
        ∑ a ∈ A, ((T a).card : ℝ) * (fourierCoeffOn g (T a)) ^ 2 *
          ∏ a' ∈ A.erase a, (fourierCoeffOn g (T a')) ^ 2 := by
    intro T hT
    have hTA : suppFinset T = A := (Finset.mem_filter.mp hT).2
    rw [hTA]
    have hcard_sum : ((∑ a : α, (T a).card : ℕ) : ℝ) = ∑ a ∈ A, ((T a).card : ℝ) := by
      rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ A)]
      intro a _ ha
      have hnot : a ∉ suppFinset T := hTA ▸ ha
      have hzero : T a = ∅ := by simpa [suppFinset] using hnot
      simp [hzero]
    rw [hcard_sum, mul_pow, ← Finset.prod_pow, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    rw [← Finset.mul_prod_erase A (fun a' => (fourierCoeffOn g (T a')) ^ 2) ha]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [sum_fiber_sum_prod A (fun B => (fourierCoeffOn g B) ^ 2)
    (fun B => (B.card : ℝ) * (fourierCoeffOn g B) ^ 2)
    (by rw [hg_bal]; norm_num) (by rw [hg_bal]; norm_num) (parseval_bool_on g)]
  ring

lemma specEntropyOn_blockCompose {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : (α → Bool) → Bool) {g : (β → Bool) → Bool}
    (hg_bal : fourierCoeffOn g ∅ = 0) :
    specEntropyOn (blockCompose f g) = specEntropyOn f + totalInfluenceOn f * specEntropyOn g := by
  have hLHS : specEntropyOn (blockCompose f g) =
      ∑ U : Finset (α × β), entH ((fourierCoeffOn (blockCompose f g) U) ^ 2) := by
    unfold specEntropyOn specEntropyReal; simp_rw [entTerm_eq_entH]; rfl
  have hHf : specEntropyOn f = ∑ A : Finset α, entH ((fourierCoeffOn f A) ^ 2) := by
    unfold specEntropyOn specEntropyReal; simp_rw [entTerm_eq_entH]; rfl
  have hHg : specEntropyOn g = ∑ B : Finset β, entH ((fourierCoeffOn g B) ^ 2) := by
    unfold specEntropyOn specEntropyReal; simp_rw [entTerm_eq_entH]; rfl
  rw [hLHS, hHf, hHg]
  unfold totalInfluenceOn
  rw [← Equiv.sum_comp finsetProdEquiv.symm]
  simp_rw [fourierCoeffOn_blockCompose f hg_bal]
  rw [← Finset.sum_fiberwise_of_maps_to (g := suppFinset) (t := Finset.univ) (by intro _ _; simp)]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro A _
  have hinner : ∀ T ∈ Finset.univ.filter (fun T : α → Finset β => suppFinset T = A),
      entH ((fourierCoeffOn f (suppFinset T) * ∏ a ∈ suppFinset T, fourierCoeffOn g (T a)) ^ 2) =
      entH ((fourierCoeffOn f A) ^ 2) * (∏ a ∈ A, (fourierCoeffOn g (T a)) ^ 2) +
      (fourierCoeffOn f A) ^ 2 *
        ∑ a ∈ A, entH ((fourierCoeffOn g (T a)) ^ 2) *
          ∏ a' ∈ A.erase a, (fourierCoeffOn g (T a')) ^ 2 := by
    intro T hT
    have hTA : suppFinset T = A := (Finset.mem_filter.mp hT).2
    rw [hTA, mul_pow, ← Finset.prod_pow]
    rw [entH_mul (sq_nonneg _) (Finset.prod_nonneg (fun a _ => sq_nonneg _))]
    rw [entH_prod A (fun a => (fourierCoeffOn g (T a)) ^ 2) (fun a _ => sq_nonneg _)]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_fiber_prod A (fun B => (fourierCoeffOn g B) ^ 2) (by rw [hg_bal]; norm_num),
    parseval_bool_on g, one_pow, mul_one]
  rw [sum_fiber_sum_prod A (fun B => (fourierCoeffOn g B) ^ 2)
    (fun B => entH ((fourierCoeffOn g B) ^ 2))
    (by rw [hg_bal]; norm_num) (by rw [hg_bal]; norm_num [entH_zero]) (parseval_bool_on g)]
  ring

def otIterH (H I : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => H + I * otIterH H I k

def iterBlockCompose {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (k : ℕ) → (Fin (m ^ k) → Bool) → Bool
  | 0 => fun x => x ⟨0, by norm_num⟩
  | k + 1 =>
      let e : Fin m × Fin (m ^ k) ≃ Fin (m ^ (k + 1)) :=
        finProdFinEquiv.trans (finCongr (by rw [pow_succ, mul_comm]))
      transportBool e (blockCompose f (iterBlockCompose f k))

lemma iterBlockCompose_spec {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hm : IsMonotone f) (hbal : fourierCoeff f ∅ = 0) :
    ∀ k : ℕ,
      IsMonotone (iterBlockCompose f k) ∧
      fourierCoeff (iterBlockCompose f k) ∅ = 0 ∧
      totalInfluence (iterBlockCompose f k) = (totalInfluence f) ^ k ∧
      specEntropy (iterBlockCompose f k) = otIterH (specEntropy f) (totalInfluence f) k
  | 0 => by
      dsimp only [iterBlockCompose]
      set i0 : Fin (m ^ 0) := ⟨0, by norm_num⟩
      have hdict_mono : IsMonotone (fun x : Fin (m ^ 0) → Bool => x i0) := by
        intro x y hxy; exact hxy i0
      have hcard0 : m ^ 0 = 1 := pow_zero m
      have hcoef : ∀ S : Finset (Fin (m ^ 0)),
          fourierCoeff (fun x : Fin (m ^ 0) → Bool => x i0) S =
            if S = {i0} then 1 else 0 := by
        intro S
        have hall_eq : ∀ j : Fin (m ^ 0), j = i0 := by
          intro j; apply Fin.ext; have := j.isLt; simp only [hcard0] at this; dsimp [i0]; omega
        have hS : S = ∅ ∨ S = {i0} := by
          by_cases h : i0 ∈ S
          · right; ext j; rw [hall_eq j]; exact iff_of_true h (Finset.mem_singleton_self i0)
          · left; ext j; rw [hall_eq j]; exact iff_of_false h (Finset.notMem_empty i0)
        rcases hS with rfl | rfl
        · have hne : (∅ : Finset (Fin (m ^ 0))) ≠ {i0} := Finset.empty_ne_singleton i0
          simp only [hne, ↓reduceIte]
          change (1 / (2 ^ (m ^ 0) : ℝ)) * ∑ x : Fin (m ^ 0) → Bool, boolSign (x i0) * walshChar ∅ x = 0
          have h1 : ∀ x : Fin (m ^ 0) → Bool, boolSign (x i0) * walshChar ∅ x = walshCharOn {i0} x := by
            intro x; rw [walshChar, Finset.prod_empty, mul_one, walshCharOn, Finset.prod_singleton]
          rw [Finset.sum_congr rfl (fun x _ => h1 x), sum_walshCharOn]
          have hne2 : ({i0} : Finset (Fin (m ^ 0))) ≠ ∅ := Finset.singleton_ne_empty i0
          simp only [hne2, ↓reduceIte, mul_zero]
        · simp only [↓reduceIte]
          unfold fourierCoeff
          have h1 : ∀ x : Fin (m ^ 0) → Bool,
              boolSign (x i0) * walshChar {i0} x = 1 := by
            intro x; rw [walshChar, Finset.prod_singleton, boolSign_mul_self]
          rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, card_bool_fun, Fintype.card_fin, hcard0]
          norm_num
      refine ⟨hdict_mono, ?_, ?_, ?_⟩
      · rw [hcoef]
        have hne : (∅ : Finset (Fin (m ^ 0))) ≠ {i0} := Finset.empty_ne_singleton i0
        simp only [hne, ↓reduceIte]
      · unfold totalInfluence
        simp_rw [hcoef]
        have hsum : ∑ S : Finset (Fin (m ^ 0)),
            (S.card : ℝ) * (if S = {i0} then (1 : ℝ) else 0) ^ 2 =
            (({i0} : Finset (Fin (m ^ 0))).card : ℝ) * 1 ^ 2 := by
          rw [Finset.sum_eq_single ({i0} : Finset (Fin (m ^ 0)))]
          · simp only [↓reduceIte]
          · intro b _ hb; simp only [hb, ↓reduceIte]; ring
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, Finset.card_singleton]; norm_num
      · unfold specEntropy
        simp_rw [hcoef]
        have hsum : ∑ S : Finset (Fin (m ^ 0)),
            entTerm (if S = {i0} then (1 : ℝ) else 0) = entTerm 1 := by
          rw [Finset.sum_eq_single ({i0} : Finset (Fin (m ^ 0)))]
          · simp only [↓reduceIte]
          · intro b _ hb; simp only [hb, ↓reduceIte, entTerm]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]; norm_num [entTerm, otIterH]
  | k + 1 => by
      obtain ⟨hmk, hbalk, hIk, hHk⟩ := iterBlockCompose_spec hm hbal k
      dsimp only [iterBlockCompose]
      set e : Fin m × Fin (m ^ k) ≃ Fin (m ^ (k + 1)) :=
        finProdFinEquiv.trans (finCongr (by rw [pow_succ, mul_comm]))
      have hm_on : IsMonotoneOn f := hm
      have hmk_on : IsMonotoneOn (iterBlockCompose f k) := hmk
      have hbal_on : fourierCoeffOn f ∅ = 0 := by
        simpa [fourierCoeffOn, fourierCoeffReal, fourierCoeff, walshCharOn, walshChar] using hbal
      have hbalk_on : fourierCoeffOn (iterBlockCompose f k) ∅ = 0 := by
        simpa [fourierCoeffOn, fourierCoeffReal, fourierCoeff, walshCharOn, walshChar] using hbalk
      have hIeq : ∀ {r : ℕ} (h : (Fin r → Bool) → Bool), totalInfluenceOn h = totalInfluence h := by
        intro r h; simp [totalInfluenceOn, totalInfluence, fourierCoeffOn, fourierCoeffReal, fourierCoeff, walshCharOn, walshChar]
      have hHeq : ∀ {r : ℕ} (h : (Fin r → Bool) → Bool), specEntropyOn h = specEntropy h := by
        intro r h; simp [specEntropyOn, specEntropyReal, specEntropy, fourierCoeffReal, fourierCoeff, walshCharOn, walshChar]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (isMonotoneOn_transportBool e _).mpr (isMonotoneOn_blockCompose hm_on hmk_on)
      · have h1 := fourierCoeffOn_transportBool_empty e (blockCompose f (iterBlockCompose f k))
        rw [balanced_blockCompose hbal_on hbalk_on] at h1
        simpa [fourierCoeffOn, fourierCoeffReal, fourierCoeff, walshCharOn, walshChar] using h1
      · rw [← hIeq, totalInfluenceOn_transportBool, totalInfluenceOn_blockCompose f hbalk_on,
          hIeq, hIeq, hIk, pow_succ']
      · rw [← hHeq, specEntropyOn_transportBool, specEntropyOn_blockCompose f hbalk_on,
          hHeq, hIeq, hHeq, hHk, otIterH]

lemma specEntropy_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) :
    0 ≤ specEntropy f := by
  unfold specEntropy
  apply Finset.sum_nonneg; intro S _
  rw [entTerm_eq_entH]
  unfold entH
  by_cases hc : (fourierCoeff f S) ^ 2 = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hpos : 0 < (fourierCoeff f S) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hc)
    have hle1 : (fourierCoeff f S) ^ 2 ≤ 1 := by
      have hp : ∑ T : Finset (Fin n), (fourierCoeff f T) ^ 2 = 1 := by
        simpa [fourierCoeffOn, fourierCoeffReal, fourierCoeff, walshCharOn, walshChar] using parseval_bool_on f
      rw [← hp]
      exact Finset.single_le_sum (fun T _ => sq_nonneg _) (Finset.mem_univ S)
    have hlog : Real.log ((fourierCoeff f S) ^ 2) ≤ 0 := Real.log_nonpos hpos.le hle1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log ((fourierCoeff f S) ^ 2) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog hlog2.le
    nlinarith

lemma otIterH_mul_sub (H I : ℝ) : ∀ k : ℕ, otIterH H I k * (I - 1) = H * (I ^ k - 1)
  | 0 => by simp [otIterH]
  | k + 1 => by
      simp only [otIterH, pow_succ']
      have ih := otIterH_mul_sub H I k
      linear_combination I * ih

theorem odonnell_tan_lower_bound {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hm : IsMonotone f) (hbal : fourierCoeff f ∅ = 0) (hI : 1 < totalInfluence f)
    {C : ℝ} (hC : IsMonotoneFEIConstant C) :
    specEntropy f / (totalInfluence f - 1) ≤ C := by
  set H := specEntropy f
  set I := totalInfluence f
  have hI_pos : 0 < I - 1 := by linarith
  have hbound : ∀ k : ℕ, otIterH H I k ≤ C * I ^ k := by
    intro k
    obtain ⟨hmk, _, hIk, hHk⟩ := iterBlockCompose_spec hm hbal k
    have := hC (m ^ k) (iterBlockCompose f k) hmk
    rwa [hIk, hHk] at this
  by_contra hlt
  push Not at hlt
  set ε : ℝ := H / (I - 1) - C
  have hε : 0 < ε := by linarith
  have hkey : ∀ k : ℕ, ε * I ^ k ≤ H / (I - 1) := by
    intro k
    have hk := hbound k
    have hm1 : otIterH H I k * (I - 1) ≤ (C * I ^ k) * (I - 1) :=
      mul_le_mul_of_nonneg_right hk hI_pos.le
    rw [otIterH_mul_sub] at hm1
    have hm2 : H * (I ^ k - 1) / (I - 1) ≤ C * I ^ k := by
      rw [div_le_iff₀ hI_pos]; exact hm1
    have hrew : H * (I ^ k - 1) / (I - 1) = (H / (I - 1)) * I ^ k - H / (I - 1) := by
      field_simp [hI_pos.ne']
    rw [hrew] at hm2
    have : (H / (I - 1) - C) * I ^ k ≤ H / (I - 1) := by linarith
    exact this
  have hge : ∀ k : ℕ, 1 + (k : ℝ) * (I - 1) ≤ I ^ k := by
    intro k
    have h1 := one_add_mul_le_pow (a := I - 1) (by linarith : (-2 : ℝ) ≤ I - 1) k
    have : 1 + (I - 1) = I := by ring
    rwa [this] at h1
  obtain ⟨k, hk⟩ := exists_nat_gt ((H / (I - 1)) / (ε * (I - 1)))
  have hεI : 0 < ε * (I - 1) := mul_pos hε hI_pos
  have hk1 : H / (I - 1) < (k : ℝ) * (ε * (I - 1)) := by
    rwa [div_lt_iff₀ hεI] at hk
  have hk2 : ε * (1 + (k : ℝ) * (I - 1)) ≤ ε * I ^ k :=
    mul_le_mul_of_nonneg_left (hge k) hε.le
  have hk3 := hkey k
  nlinarith


end C71a

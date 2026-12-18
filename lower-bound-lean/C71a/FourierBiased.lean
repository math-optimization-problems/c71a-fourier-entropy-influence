module

public import C71a.FourierUniform
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace C71a


def ValidBias {α : Type*} (x : α → ℝ) : Prop := ∀ i : α, |x i| < 1

lemma validBias_zero (α : Type*) : ValidBias (fun _ : α => (0 : ℝ)) := by
  intro _; simp

lemma validBias_neg {α : Type*} {x : α → ℝ} (hx : ValidBias x) : ValidBias (fun i => -x i) := by
  intro i; simpa using hx i

lemma validBias_var_pos {α : Type*} {x : α → ℝ} (hx : ValidBias x) (i : α) :
    0 < 1 - (x i) ^ 2 := by
  have h := abs_lt.mp (hx i); nlinarith

lemma validBias_sqrt_pos {α : Type*} {x : α → ℝ} (hx : ValidBias x) (i : α) :
    0 < Real.sqrt (1 - (x i) ^ 2) :=
  Real.sqrt_pos.mpr (validBias_var_pos hx i)

lemma validBias_sqrt_sq {α : Type*} {x : α → ℝ} (hx : ValidBias x) (i : α) :
    Real.sqrt (1 - (x i) ^ 2) ^ 2 = 1 - (x i) ^ 2 :=
  Real.sq_sqrt (validBias_var_pos hx i).le

noncomputable def bitWt (p : ℝ) (b : Bool) : ℝ := (1 + p * boolSign b) / 2

lemma bitWt_pos {p : ℝ} (hp : |p| < 1) (b : Bool) : 0 < bitWt p b := by
  have h := abs_lt.mp hp; cases b <;> simp [bitWt, boolSign] <;> linarith

lemma bitWt_sum (p : ℝ) : bitWt p false + bitWt p true = 1 := by
  simp [bitWt, boolSign]; ring

noncomputable def bitChi (p : ℝ) (b : Bool) : ℝ :=
  (boolSign b - p) / Real.sqrt (1 - p ^ 2)

lemma bitChi_mean {p : ℝ} (hp : |p| < 1) :
    bitWt p false * bitChi p false + bitWt p true * bitChi p true = 0 := by
  have hs : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by have := abs_lt.mp hp; nlinarith)).ne'
  simp only [bitWt, bitChi, boolSign, Bool.false_eq_true, ↓reduceIte]
  field_simp; ring

lemma bitChi_sq_mean {p : ℝ} (hp : |p| < 1) :
    bitWt p false * (bitChi p false * bitChi p false) +
    bitWt p true * (bitChi p true * bitChi p true) = 1 := by
  have hv : 0 < 1 - p ^ 2 := by have := abs_lt.mp hp; nlinarith
  have hs : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsq : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hv.le
  simp only [bitWt, bitChi, boolSign, Bool.false_eq_true, ↓reduceIte]
  field_simp
  nlinarith

lemma bitChi_expand (p : ℝ) (b : Bool) (hp : |p| < 1) :
    boolSign b = p + Real.sqrt (1 - p ^ 2) * bitChi p b := by
  have hs : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by have := abs_lt.mp hp; nlinarith)).ne'
  simp only [bitChi]; field_simp; ring

noncomputable def muB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (z : α → Bool) : ℝ :=
  ∏ i : α, bitWt (x i) (z i)

lemma muB_pos {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x) (z : α → Bool) :
    0 < muB x z :=
  Finset.prod_pos (fun i _ => bitWt_pos (hx i) (z i))

lemma sum_muB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) :
    ∑ z : α → Bool, muB x z = 1 := by
  unfold muB
  rw [← Fintype.prod_sum (fun i b => bitWt (x i) b)]
  apply Finset.prod_eq_one; intro i _
  simp [bitWt_sum, add_comm]

lemma muB_zero {α : Type*} [Fintype α] [DecidableEq α] (z : α → Bool) :
    muB (fun _ : α => (0 : ℝ)) z = 1 / (2 ^ Fintype.card α : ℝ) := by
  unfold muB
  have h : ∀ i : α, bitWt 0 (z i) = 1 / 2 := by intro i; simp [bitWt]
  simp_rw [h, Finset.prod_const, Finset.card_univ, one_div, inv_pow]

noncomputable def expB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F : (α → Bool) → ℝ) : ℝ :=
  ∑ z : α → Bool, muB x z * F z

noncomputable def expBoolB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool) : ℝ :=
  expB x (fun z => boolSign (f z))

lemma expB_add {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F G : (α → Bool) → ℝ) :
    expB x (fun z => F z + G z) = expB x F + expB x G := by
  simp only [expB, mul_add, Finset.sum_add_distrib]

lemma expB_sub {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F G : (α → Bool) → ℝ) :
    expB x (fun z => F z - G z) = expB x F - expB x G := by
  simp only [expB, mul_sub, Finset.sum_sub_distrib]

lemma expB_smul {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (c : ℝ) (F : (α → Bool) → ℝ) :
    expB x (fun z => c * F z) = c * expB x F := by
  simp only [expB, Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring

lemma expB_const {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (c : ℝ) :
    expB x (fun _ => c) = c := by
  simp only [expB, ← Finset.sum_mul, sum_muB, one_mul]

lemma expB_sum {α ι : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (s : Finset ι) (F : ι → (α → Bool) → ℝ) :
    expB x (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, expB x (F i) := by
  simp only [expB, Finset.mul_sum]; exact Finset.sum_comm

lemma expB_nonneg {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    {F : (α → Bool) → ℝ} (hF : ∀ z, 0 ≤ F z) : 0 ≤ expB x F :=
  Finset.sum_nonneg (fun z _ => mul_nonneg (muB_pos hx z).le (hF z))

lemma expB_prod {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ)
    (g : α → Bool → ℝ) :
    expB x (fun z => ∏ i : α, g i (z i)) =
      ∏ i : α, (bitWt (x i) false * g i false + bitWt (x i) true * g i true) := by
  unfold expB muB
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitWt (x i) b * g i b)]
  apply Finset.prod_congr rfl; intro i _
  simp [add_comm]

noncomputable def chiB {α : Type*} (x : α → ℝ) (S : Finset α) (z : α → Bool) : ℝ :=
  ∏ i ∈ S, bitChi (x i) (z i)

lemma chiB_empty {α : Type*} (x : α → ℝ) (z : α → Bool) : chiB x ∅ z = 1 := by
  simp [chiB]

lemma chiB_singleton {α : Type*} (x : α → ℝ) (i : α) (z : α → Bool) :
    chiB x {i} z = bitChi (x i) (z i) := by
  simp [chiB]

lemma chiB_zero {α : Type*} (S : Finset α) (z : α → Bool) :
    chiB (fun _ : α => (0 : ℝ)) S z = walshCharOn S z := by
  unfold chiB walshCharOn
  apply Finset.prod_congr rfl; intro i _; simp [bitChi]

lemma chiB_insert {α : Type*} [DecidableEq α] (x : α → ℝ) {i : α} {S : Finset α} (hi : i ∉ S)
    (z : α → Bool) : chiB x (insert i S) z = bitChi (x i) (z i) * chiB x S z := by
  simp [chiB, hi]

noncomputable def fhatB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F : (α → Bool) → ℝ)
    (S : Finset α) : ℝ :=
  expB x (fun z => F z * chiB x S z)

noncomputable def fhatBoolB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool)
    (S : Finset α) : ℝ :=
  fhatB x (fun z => boolSign (f z)) S

lemma fhatB_empty {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F : (α → Bool) → ℝ) :
    fhatB x F ∅ = expB x F := by
  simp [fhatB, chiB]

lemma fhatB_zero {α : Type*} [Fintype α] [DecidableEq α] (F : (α → Bool) → ℝ) (S : Finset α) :
    fhatB (fun _ => 0) F S = fourierCoeffReal F S := by
  simp only [fhatB, expB, muB_zero, chiB_zero, fourierCoeffReal, Finset.mul_sum]

lemma fhatB_add {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F G : (α → Bool) → ℝ) (S : Finset α) :
    fhatB x (fun z => F z + G z) S = fhatB x F S + fhatB x G S := by
  simp only [fhatB, add_mul, expB_add]

lemma fhatB_sub {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (F G : (α → Bool) → ℝ) (S : Finset α) :
    fhatB x (fun z => F z - G z) S = fhatB x F S - fhatB x G S := by
  simp only [fhatB, sub_mul, expB_sub]

lemma fhatB_smul {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (c : ℝ) (F : (α → Bool) → ℝ) (S : Finset α) :
    fhatB x (fun z => c * F z) S = c * fhatB x F S := by
  simp only [fhatB, mul_assoc, expB_smul]

lemma fhatB_sum {α ι : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (s : Finset ι)
    (F : ι → (α → Bool) → ℝ) (S : Finset α) :
    fhatB x (fun z => ∑ i ∈ s, F i z) S = ∑ i ∈ s, fhatB x (F i) S := by
  simp only [fhatB, Finset.sum_mul, expB_sum]

lemma chiB_orthonormal {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (S T : Finset α) :
    expB x (fun z => chiB x S z * chiB x T z) = if S = T then 1 else 0 := by
  have heq : ∀ z, chiB x S z * chiB x T z =
      ∏ i : α, (if i ∈ S then bitChi (x i) (z i) else 1) *
               (if i ∈ T then bitChi (x i) (z i) else 1) := by
    intro z; simp only [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, chiB]
  simp_rw [heq]
  rw [expB_prod x (fun i b => (if i ∈ S then bitChi (x i) b else 1) *
    (if i ∈ T then bitChi (x i) b else 1))]
  by_cases hST : S = T
  · subst hST; simp only [↓reduceIte]
    apply Finset.prod_eq_one; intro i _
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact bitChi_sq_mean (hx i)
    · simp only [hi, ↓reduceIte, mul_one]; exact bitWt_sum (x i)
  · simp only [hST, ↓reduceIte]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall; push Not at hall
      apply hST; ext i; exact ⟨fun h => (hall i).1 h, fun h => by_contra fun hn => (hall i).2 hn h⟩
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceIte, mul_one]; exact bitChi_mean (hx i)
    · simp only [h1, h2, ↓reduceIte, one_mul]; exact bitChi_mean (hx i)

lemma sum_chiB_mul {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (y z : α → Bool) :
    ∑ S : Finset α, chiB x S y * chiB x S z = if y = z then (muB x z)⁻¹ else 0 := by
  have hfac : ∀ S : Finset α, chiB x S y * chiB x S z =
      ∏ i ∈ S, (bitChi (x i) (y i) * bitChi (x i) (z i)) := by
    intro S; simp only [chiB, Finset.prod_mul_distrib]
  simp_rw [hfac]
  rw [show (∑ S : Finset α, ∏ i ∈ S, bitChi (x i) (y i) * bitChi (x i) (z i)) =
      ∑ S ∈ (Finset.univ : Finset α).powerset, ∏ i ∈ S, bitChi (x i) (y i) * bitChi (x i) (z i) by
    rw [Finset.powerset_univ]]
  rw [← Finset.prod_one_add]
  by_cases hyz : y = z
  · subst hyz; simp only [↓reduceIte, muB, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro i _
    have hv := validBias_var_pos hx i
    have hs := (validBias_sqrt_pos hx i).ne'
    have hsq := validBias_sqrt_sq hx i
    have hp := abs_lt.mp (hx i)
    have h1 : 1 - x i ≠ 0 := by linarith
    have h2 : 1 + x i ≠ 0 := by linarith
    have h3 : 1 + -x i ≠ 0 := by linarith
    cases y i <;> simp only [bitChi, bitWt, boolSign, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp <;> nlinarith
  · simp only [hyz, ↓reduceIte]
    have hex : ∃ i, y i ≠ z i := by
      by_contra h; push Not at h; exact hyz (funext h)
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hv := validBias_var_pos hx i
    have hs := (validBias_sqrt_pos hx i).ne'
    have hsq := validBias_sqrt_sq hx i
    cases hyi : y i <;> cases hzi : z i
    · exact absurd (hyi.trans hzi.symm) hi
    · simp only [bitChi, boolSign, Bool.false_eq_true, ↓reduceIte]; field_simp; nlinarith
    · simp only [bitChi, boolSign, Bool.false_eq_true, ↓reduceIte]; field_simp; nlinarith
    · exact absurd (hyi.trans hzi.symm) hi

lemma fourierB_inversion {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (F : (α → Bool) → ℝ) (z : α → Bool) :
    ∑ S : Finset α, fhatB x F S * chiB x S z = F z := by
  calc ∑ S : Finset α, fhatB x F S * chiB x S z
      = ∑ S : Finset α, ∑ y : α → Bool, muB x y * F y * (chiB x S y * chiB x S z) := by
          apply Finset.sum_congr rfl; intro S _
          simp only [fhatB, expB, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro y _; ring
    _ = ∑ y : α → Bool, muB x y * F y * (∑ S : Finset α, chiB x S y * chiB x S z) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _; rw [Finset.mul_sum]
    _ = ∑ y : α → Bool, if y = z then F z else 0 := by
          apply Finset.sum_congr rfl; intro y _
          rw [sum_chiB_mul hx y z]
          by_cases h : y = z
          · subst h; simp only [↓reduceIte]; have hmp := (muB_pos hx y).ne'; field_simp
          · simp [h]
    _ = F z := by simp

lemma plancherelB {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (F G : (α → Bool) → ℝ) :
    ∑ S : Finset α, fhatB x F S * fhatB x G S = expB x (fun z => F z * G z) := by
  calc ∑ S : Finset α, fhatB x F S * fhatB x G S
      = ∑ z : α → Bool, muB x z * (∑ S : Finset α, fhatB x F S * chiB x S z) * G z := by
          simp only [fhatB, expB]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro S _; ring
    _ = expB x (fun z => F z * G z) := by
          simp_rw [fourierB_inversion hx, expB, mul_assoc]

lemma parsevalBoolB {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (f : (α → Bool) → Bool) :
    ∑ S : Finset α, (fhatBoolB x f S) ^ 2 = 1 := by
  have hp := plancherelB hx (fun z => boolSign (f z)) (fun z => boolSign (f z))
  simp_rw [sq, fhatBoolB, boolSign_mul_self] at hp ⊢
  rw [hp, expB_const]

lemma abs_expBoolB_le_one {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (f : (α → Bool) → Bool) : |expBoolB x f| ≤ 1 := by
  have h1 : (expBoolB x f) ^ 2 ≤ 1 := by
    rw [← parsevalBoolB hx f]
    have he : expBoolB x f = fhatBoolB x f ∅ := (fhatB_empty x _).symm
    rw [he]
    exact Finset.single_le_sum (fun S _ => sq_nonneg _) (Finset.mem_univ ∅)
  nlinarith [sq_abs (expBoolB x f)]

noncomputable def entB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool) : ℝ :=
  ∑ S : Finset α, entTerm (fhatBoolB x f S)

noncomputable def infB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool) : ℝ :=
  ∑ S : Finset α, (S.card : ℝ) * (fhatBoolB x f S) ^ 2

noncomputable def etaB (z : ℝ) : ℝ := entH (z ^ 2) + entH (1 - z ^ 2)

noncomputable def psiB (C : ℝ) {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool) : ℝ :=
  entB x f - etaB (expBoolB x f) - C * (infB x f - 1 + (expBoolB x f) ^ 2)

lemma entB_zero {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool) :
    entB (fun _ => 0) f = specEntropyOn f := by
  simp only [entB, specEntropyOn, specEntropyReal, fhatBoolB, fhatB_zero]

lemma infB_zero {α : Type*} [Fintype α] [DecidableEq α] (f : (α → Bool) → Bool) :
    infB (fun _ => 0) f = totalInfluenceOn f := by
  simp only [infB, totalInfluenceOn, fhatBoolB, fourierCoeffOn, fhatB_zero]

lemma etaB_zero : etaB 0 = 0 := by simp [etaB, entH_zero, entH_one]

noncomputable def halfDiff {α : Type*} [DecidableEq α] (F : (α → Bool) → ℝ) (i : α)
    (z : α → Bool) : ℝ :=
  (F (Function.update z i true) - F (Function.update z i false)) / 2

noncomputable def pivB {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ)
    (f : (α → Bool) → Bool) (i : α) : ℝ :=
  expB x (halfDiff (fun z => boolSign (f z)) i)

lemma expB_coord_indep {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (i : α)
    (G : (α → Bool) → ℝ) (hG : ∀ z b, G (Function.update z i b) = G z)
    (g : Bool → ℝ) :
    expB x (fun z => G z * g (z i)) =
      (bitWt (x i) false * g false + bitWt (x i) true * g true) * expB x G := by
  let e : Bool × ({j : α // j ≠ i} → Bool) ≃ (α → Bool) :=
    { toFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      invFun := fun z => (z i, fun j => z j.1)
      left_inv := fun ⟨b, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun z => by funext j; by_cases h : j = i <;> simp [h] }
  have hmu : ∀ b r, muB x (e (b, r)) =
      bitWt (x i) b * ∏ j ∈ Finset.univ.erase i, bitWt (x j) (e (false, r) j) := by
    intro b r; unfold muB
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · apply Finset.prod_congr rfl; intro j hj; simp [e, Finset.ne_of_mem_erase hj]
  have hGe : ∀ b r, G (e (b, r)) = G (e (false, r)) := by
    intro b r
    have : e (b, r) = Function.update (e (false, r)) i b := by
      funext j; by_cases h : j = i <;> simp [h, e]
    rw [this, hG]
  unfold expB
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk, ↓reduceDIte]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hA : ∑ r : {j : α // j ≠ i} → Bool,
      (muB x (e (true, r)) * (G (e (true, r)) * g true) +
       muB x (e (false, r)) * (G (e (false, r)) * g false)) =
      (bitWt (x i) false * g false + bitWt (x i) true * g true) *
      ∑ r : {j : α // j ≠ i} → Bool,
        (∏ j ∈ Finset.univ.erase i, bitWt (x j) (e (false, r) j)) * G (e (false, r)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [hmu true r, hmu false r, hGe true r]; ring
  have hB : ∑ r : {j : α // j ≠ i} → Bool,
      (muB x (e (true, r)) * G (e (true, r)) + muB x (e (false, r)) * G (e (false, r))) =
      ∑ r : {j : α // j ≠ i} → Bool,
        (∏ j ∈ Finset.univ.erase i, bitWt (x j) (e (false, r) j)) * G (e (false, r)) := by
    apply Finset.sum_congr rfl; intro r _
    rw [hmu true r, hmu false r, hGe true r]
    linear_combination (∏ j ∈ Finset.univ.erase i, bitWt (x j) (e (false, r) j)) *
      G (e (false, r)) * (bitWt_sum (x i))
  simpa only [e, Equiv.coe_fn_mk] using hA.trans (congrArg _ hB.symm)

lemma fhatB_halfDiff {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (F : (α → Bool) → ℝ) (i : α) (S : Finset α) :
    fhatB x (halfDiff F i) S =
      if i ∈ S then 0 else fhatB x F (insert i S) / Real.sqrt (1 - (x i) ^ 2) := by
  have hd_ind : ∀ z b, halfDiff F i (Function.update z i b) = halfDiff F i z := by
    intro z b; simp [halfDiff]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, fhatB]
    have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
    have hce : ∀ z, halfDiff F i z * chiB x S z =
        (halfDiff F i z * chiB x (S.erase i) z) * bitChi (x i) (z i) := by
      intro z; conv_lhs => rw [hS]
      rw [chiB_insert x (Finset.notMem_erase i S)]; ring
    simp_rw [hce]
    rw [expB_coord_indep i]
    · rw [bitChi_mean (hx i), zero_mul]
    · intro z b; rw [hd_ind]
      congr 1; unfold chiB; apply Finset.prod_congr rfl; intro j hj
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · simp only [hi, ↓reduceIte]
    have hs : Real.sqrt (1 - (x i) ^ 2) ≠ 0 := (validBias_sqrt_pos hx i).ne'
    have hsq := validBias_sqrt_sq hx i
    rw [eq_div_iff hs]
    have hFt : ∀ z b, F (Function.update (Function.update z i b) i true) = F (Function.update z i true) := by
      intro z b; simp
    have hFf : ∀ z b, F (Function.update (Function.update z i b) i false) = F (Function.update z i false) := by
      intro z b; simp
    have hc_ind : ∀ z b, chiB x S (Function.update z i b) = chiB x S z := by
      intro z b; unfold chiB; apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [Function.update_of_ne hne]
    have hdec : ∀ z, F z * chiB x (insert i S) z =
        (F (Function.update z i true) * chiB x S z) * (if z i then bitChi (x i) true else 0) +
        (F (Function.update z i false) * chiB x S z) * (if z i then 0 else bitChi (x i) false) := by
      intro z; rw [chiB_insert x hi]
      cases hz : z i <;>
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero] <;>
        rw [Function.update_eq_self_iff.mpr hz.symm] <;> ring
    change fhatB x (halfDiff F i) S * Real.sqrt (1 - (x i) ^ 2) = fhatB x F (insert i S)
    unfold fhatB
    simp_rw [hdec]
    rw [expB_add,
        expB_coord_indep i (fun z => F (Function.update z i true) * chiB x S z)
          (fun z b => by rw [hFt, hc_ind]) (fun b => if b then bitChi (x i) true else 0),
        expB_coord_indep i (fun z => F (Function.update z i false) * chiB x S z)
          (fun z b => by rw [hFf, hc_ind]) (fun b => if b then 0 else bitChi (x i) false)]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero]
    have hwt : bitWt (x i) true * bitChi (x i) true = Real.sqrt (1 - (x i) ^ 2) / 2 := by
      simp only [bitWt, bitChi, boolSign, ↓reduceIte]; field_simp; nlinarith
    have hwf : bitWt (x i) false * bitChi (x i) false = -(Real.sqrt (1 - (x i) ^ 2) / 2) := by
      simp only [bitWt, bitChi, boolSign, Bool.false_eq_true, ↓reduceIte]; field_simp; nlinarith
    rw [hwt, hwf]
    have hhd : ∀ z, halfDiff F i z * chiB x S z =
        (1 / 2) * (F (Function.update z i true) * chiB x S z -
                   F (Function.update z i false) * chiB x S z) := by
      intro z; unfold halfDiff; ring
    simp_rw [hhd]
    rw [expB_smul, expB_sub]; ring

lemma fhatBoolB_singleton {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (f : (α → Bool) → Bool) (i : α) :
    fhatBoolB x f {i} = Real.sqrt (1 - (x i) ^ 2) * pivB x f i := by
  have h := fhatB_halfDiff hx (fun z => boolSign (f z)) i ∅
  simp only [Finset.notMem_empty, ↓reduceIte, fhatB_empty] at h
  have hs := (validBias_sqrt_pos hx i).ne'
  change fhatB x (fun z => boolSign (f z)) (insert i ∅) = _
  rw [eq_div_iff hs] at h
  unfold pivB; linarith

lemma pivB_nonneg {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    {f : (α → Bool) → Bool} (hm : IsMonotoneOn f) (i : α) : 0 ≤ pivB x f i := by
  apply expB_nonneg hx; intro z; unfold halfDiff
  have hle : f (Function.update z i false) ≤ f (Function.update z i true) := by
    apply hm; intro j; by_cases h : j = i <;> simp [h]
  cases hf : f (Function.update z i false) <;> cases ht : f (Function.update z i true) <;>
    simp_all [boolSign]
  exact absurd hle (by decide)

lemma sum_sq_mem_eq_var_pivB {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    {f : (α → Bool) → Bool} (hm : IsMonotoneOn f) (i : α) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset α => i ∈ S), (fhatBoolB x f S) ^ 2 =
      (1 - (x i) ^ 2) * pivB x f i := by
  have hsq_eq : ∀ z, halfDiff (fun w => boolSign (f w)) i z *
      halfDiff (fun w => boolSign (f w)) i z = halfDiff (fun w => boolSign (f w)) i z := by
    intro z; unfold halfDiff
    have hle : f (Function.update z i false) ≤ f (Function.update z i true) := by
      apply hm; intro j; by_cases h : j = i <;> simp [h]
    cases hf : f (Function.update z i false) <;> cases ht : f (Function.update z i true) <;>
      simp_all [boolSign]
    exact absurd hle (by decide)
  have hp := plancherelB hx (halfDiff (fun w => boolSign (f w)) i) (halfDiff (fun w => boolSign (f w)) i)
  simp_rw [hsq_eq] at hp
  change _ = pivB x f i at hp
  simp_rw [fhatB_halfDiff hx] at hp
  have hv := validBias_var_pos hx i
  have hsqv := validBias_sqrt_sq hx i
  have h1 : pivB x f i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset α => i ∉ S),
        (fhatBoolB x f (insert i S)) ^ 2 / (1 - (x i) ^ 2) := by
    rw [← hp, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, not_false_eq_true, ← sq, div_pow, hsqv, fhatBoolB]
  rw [h1, ← Finset.sum_div, mul_div_cancel₀ _ hv.ne']
  symm
  apply Finset.sum_bij (fun S _ => insert i S)
  · intro S _; simp
  · intro S1 h1 S2 h2 heq
    have hn1 : i ∉ S1 := (Finset.mem_filter.mp h1).2
    have hn2 : i ∉ S2 := (Finset.mem_filter.mp h2).2
    rw [← Finset.erase_insert hn1, ← Finset.erase_insert hn2, heq]
  · intro T hT
    have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
    exact ⟨T.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i T⟩,
      Finset.insert_erase hiT⟩
  · intro _ _; rfl

lemma infB_eq_sum_var_pivB {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    {f : (α → Bool) → Bool} (hm : IsMonotoneOn f) :
    infB x f = ∑ i : α, (1 - (x i) ^ 2) * pivB x f i := by
  simp_rw [← sum_sq_mem_eq_var_pivB hx hm, Finset.sum_filter]
  rw [Finset.sum_comm]; unfold infB
  apply Finset.sum_congr rfl; intro S _
  simp [Finset.sum_ite_mem]

lemma fhatB_eq_uniform_shift {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (F : (α → Bool) → ℝ) (S : Finset α) :
    fhatB x F S =
      (∏ j ∈ S, Real.sqrt (1 - (x j) ^ 2)) *
      ∑ T ∈ Finset.univ.filter (fun T : Finset α => S ⊆ T),
        fourierCoeffReal F T * ∏ j ∈ T \ S, x j := by
  have hexp : ∀ z, F z = ∑ T : Finset α, fourierCoeffReal F T *
      ∑ U ∈ T.powerset, (∏ j ∈ T \ U, x j) * (∏ j ∈ U, Real.sqrt (1 - (x j) ^ 2)) * chiB x U z := by
    intro z
    rw [← fourier_inversion F z]
    apply Finset.sum_congr rfl; intro T _
    congr 1; unfold walshCharOn
    have hb : ∀ j ∈ T, boolSign (z j) = Real.sqrt (1 - (x j) ^ 2) * bitChi (x j) (z j) + x j :=
      fun j _ => (bitChi_expand (x j) (z j) (hx j)).trans (add_comm _ _)
    rw [Finset.prod_congr rfl hb, Finset.prod_add]
    apply Finset.sum_congr rfl; intro U _
    rw [Finset.prod_mul_distrib]; unfold chiB; ring
  have hcur : fhatB x F S = expB x (fun z => (∑ T : Finset α, fourierCoeffReal F T *
      ∑ U ∈ T.powerset, (∏ j ∈ T \ U, x j) * (∏ j ∈ U, Real.sqrt (1 - (x j) ^ 2)) * chiB x U z) *
      chiB x S z) := by
    unfold fhatB; apply Finset.sum_congr rfl; intro z _; dsimp only; rw [← hexp z]
  rw [hcur]
  simp_rw [Finset.sum_mul, expB_sum, mul_assoc, expB_smul, ← mul_assoc]
  have hinner : ∀ T : Finset α,
      expB x (fun z => (∑ U ∈ T.powerset,
        (∏ j ∈ T \ U, x j) * (∏ j ∈ U, Real.sqrt (1 - (x j) ^ 2)) * chiB x U z) * chiB x S z) =
      if S ⊆ T then (∏ j ∈ T \ S, x j) * (∏ j ∈ S, Real.sqrt (1 - (x j) ^ 2)) else 0 := by
    intro T
    simp_rw [Finset.sum_mul, expB_sum, mul_assoc, expB_smul]
    simp_rw [chiB_orthonormal hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_powerset]
  simp_rw [hinner, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro T _
  by_cases hST : S ⊆ T <;> simp [hST]
  ring

lemma expB_eq_uniform_eval {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (F : (α → Bool) → ℝ) :
    expB x F = ∑ T : Finset α, fourierCoeffReal F T * ∏ j ∈ T, x j := by
  rw [← fhatB_empty, fhatB_eq_uniform_shift hx]
  simp

lemma pivB_eq_uniform_eval {α : Type*} [Fintype α] [DecidableEq α] {x : α → ℝ} (hx : ValidBias x)
    (f : (α → Bool) → Bool) (i : α) :
    pivB x f i = ∑ T ∈ Finset.univ.filter (fun T : Finset α => ({i} : Finset α) ⊆ T),
      fourierCoeffOn f T * ∏ j ∈ T \ {i}, x j := by
  have h1 := fhatBoolB_singleton hx f i
  have h2 := fhatB_eq_uniform_shift hx (fun z => boolSign (f z)) {i}
  simp only [Finset.prod_singleton] at h2
  have hs := (validBias_sqrt_pos hx i).ne'
  exact mul_left_cancel₀ hs (h1.symm.trans h2)

lemma fhatB_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x : β → ℝ) (F : (α → Bool) → ℝ) (S : Finset β) :
    fhatB x (fun y => F (y ∘ e)) S = fhatB (x ∘ e) F (S.map e.symm.toEmbedding) := by
  let pe : (α → Bool) ≃ (β → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold fhatB expB
  rw [← Equiv.sum_comp pe]
  apply Finset.sum_congr rfl; intro z _
  have hpe : ∀ b, pe z b = z (e.symm b) := fun _ => rfl
  have hcomp : F (pe z ∘ e) = F z := by
    congr 1; funext a; simp [hpe]
  have hmu : muB x (pe z) = muB (x ∘ e) z := by
    unfold muB; rw [← Equiv.prod_comp e]; simp [hpe]
  have hchi : chiB x S (pe z) = chiB (x ∘ e) (S.map e.symm.toEmbedding) z := by
    unfold chiB; rw [Finset.prod_map]
    apply Finset.prod_congr rfl; intro b _; simp [hpe]
  dsimp only
  rw [hcomp, hmu, hchi]

lemma expBoolB_eq_zero_of_antisym {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) (x : α → ℝ)
    (f : (α → Bool) → Bool)
    (hx : ∀ i, x (σ i) = -x i)
    (hf : ∀ z, f (fun i => !(z (σ i))) = !(f z)) :
    expBoolB x f = 0 := by
  let pe : (α → Bool) ≃ (α → Bool) :=
    { toFun := fun z i => !(z (σ i))
      invFun := fun z i => !(z (σ.symm i))
      left_inv := fun z => by funext i; simp
      right_inv := fun z => by funext i; simp }
  have hsum : expBoolB x f = -expBoolB x f := by
    unfold expBoolB expB
    conv_lhs => rw [← Equiv.sum_comp pe]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro z _
    have hmu : muB x (pe z) = muB x z := by
      unfold muB
      conv_rhs => rw [← Equiv.prod_comp σ (fun i => bitWt (x i) (z i))]
      apply Finset.prod_congr rfl; intro i _
      simp only [pe, Equiv.coe_fn_mk, bitWt, boolSign_not, hx]
      ring
    have hfz : boolSign (f (pe z)) = -boolSign (f z) := by
      simp only [pe, Equiv.coe_fn_mk, hf, boolSign_not]
    change muB x (pe z) * boolSign (f (pe z)) = -(muB x z * boolSign (f z))
    rw [hmu, hfz]; ring
  linarith

def dualGate {α : Type*} (f : (α → Bool) → Bool) : (α → Bool) → Bool :=
  fun z => !(f (fun i => !(z i)))

lemma dualGate_mono {α : Type*} {f : (α → Bool) → Bool} (hm : IsMonotoneOn f) :
    IsMonotoneOn (dualGate f) := by
  intro x y hxy
  have hle : f (fun i => !(y i)) ≤ f (fun i => !(x i)) := by
    apply hm; intro i
    have := hxy i; cases hx : x i <;> cases hy : y i <;> simp_all
  unfold dualGate
  cases ha : f (fun i => !(x i)) <;> cases hb : f (fun i => !(y i)) <;> simp_all

lemma fhatBoolB_dualGate {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool)
    (S : Finset α) :
    fhatBoolB (fun i => -x i) (dualGate f) S = -((-1 : ℝ) ^ S.card * fhatBoolB x f S) := by
  let pe : (α → Bool) ≃ (α → Bool) :=
    { toFun := fun z i => !(z i)
      invFun := fun z i => !(z i)
      left_inv := fun z => by funext i; simp
      right_inv := fun z => by funext i; simp }
  unfold fhatBoolB fhatB expB
  conv_lhs => rw [← Equiv.sum_comp pe]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro z _
  have hmu : muB (fun i => -x i) (pe z) = muB x z := by
    unfold muB; apply Finset.prod_congr rfl; intro i _
    simp only [pe, Equiv.coe_fn_mk, bitWt, boolSign_not]; ring
  have hf : boolSign (dualGate f (pe z)) = -boolSign (f z) := by
    simp [dualGate, pe, boolSign_not]
  have hchi : chiB (fun i => -x i) S (pe z) = (-1 : ℝ) ^ S.card * chiB x S z := by
    unfold chiB
    have hpt : ∀ i ∈ S, bitChi (-x i) (pe z i) = (-1 : ℝ) * bitChi (x i) (z i) := by
      intro i _; simp only [pe, Equiv.coe_fn_mk, bitChi, boolSign_not, neg_sq]; ring
    rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const]
  change muB (fun i => -x i) (pe z) * (boolSign (dualGate f (pe z)) * chiB (fun i => -x i) S (pe z)) = _
  rw [hmu, hf, hchi]; ring

lemma dualGate_spec (C : ℝ) {α : Type*} [Fintype α] [DecidableEq α] (x : α → ℝ) (f : (α → Bool) → Bool) :
    expBoolB (fun i => -x i) (dualGate f) = -expBoolB x f ∧
    psiB C (fun i => -x i) (dualGate f) = psiB C x f := by
  have hm : expBoolB (fun i => -x i) (dualGate f) = -expBoolB x f := by
    unfold expBoolB; rw [← fhatB_empty, ← fhatB_empty]
    change fhatBoolB (fun i => -x i) (dualGate f) ∅ = -fhatBoolB x f ∅
    rw [fhatBoolB_dualGate]; simp
  have hsq : ∀ S, (fhatBoolB (fun i => -x i) (dualGate f) S) ^ 2 = (fhatBoolB x f S) ^ 2 := by
    intro S; rw [fhatBoolB_dualGate, neg_sq, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]
    norm_num
  have hent : entB (fun i => -x i) (dualGate f) = entB x f := by
    unfold entB; apply Finset.sum_congr rfl; intro S _
    rw [entTerm_eq_entH, entTerm_eq_entH, hsq]
  have hinf : infB (fun i => -x i) (dualGate f) = infB x f := by
    unfold infB; apply Finset.sum_congr rfl; intro S _; rw [hsq]
  refine ⟨hm, ?_⟩
  simp only [psiB, hent, hinf, hm, etaB, neg_sq]

lemma sum_entH_div {ι : Type*} (s : Finset ι) (p : ι → ℝ) {v : ℝ} (hv : 0 < v)
    (hp : ∀ t ∈ s, 0 ≤ p t) (hsum : ∑ t ∈ s, p t = v) :
    ∑ t ∈ s, entH (p t / v) = (∑ t ∈ s, entH (p t) - entH v) / v := by
  have h1 : ∀ t ∈ s, entH (p t) = v * entH (p t / v) + (p t / v) * entH v := by
    intro t ht
    have heq : p t = v * (p t / v) := (mul_div_cancel₀ _ hv.ne').symm
    conv_lhs => rw [heq]
    rw [entH_mul hv.le (div_nonneg (hp t ht) hv.le)]; ring
  have hs : ∑ t ∈ s, entH (p t) = v * ∑ t ∈ s, entH (p t / v) + entH v := by
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.sum_div, hsum, div_self hv.ne', one_mul]
  rw [eq_div_iff hv.ne']; linarith

lemma entH_prod_exact {ι : Type*} [DecidableEq ι] (S : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ S, 0 ≤ q i) :
    entH (∏ i ∈ S, q i) = ∑ i ∈ S, (∏ j ∈ S.erase i, q j) * entH (q i) := by
  induction S using Finset.induction with
  | empty => simp [entH_one]
  | @insert a s ha ih =>
    have ha0 : 0 ≤ q a := hq a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ q i := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, entH_mul ha0 (Finset.prod_nonneg hs0), ih hs0,
        Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i hi
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

def sigmaCompose {α : Type*} {β : α → Type*}
    (f : (α → Bool) → Bool) (G : (i : α) → (β i → Bool) → Bool) :
    ((i : α) × β i → Bool) → Bool :=
  fun z => f (fun i => G i (fun b => z ⟨i, b⟩))

lemma sigmaCompose_mono {α : Type*} {β : α → Type*}
    {f : (α → Bool) → Bool} {G : (i : α) → (β i → Bool) → Bool}
    (hf : IsMonotoneOn f) (hG : ∀ i, IsMonotoneOn (G i)) :
    IsMonotoneOn (sigmaCompose f G) := by
  intro x y hxy
  exact hf _ _ (fun i => hG i _ _ (fun b => hxy ⟨i, b⟩))

def finsetSigmaEquiv {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] :
    Finset ((i : α) × β i) ≃ ((i : α) → Finset (β i)) where
  toFun T i := Finset.univ.filter (fun b => ⟨i, b⟩ ∈ T)
  invFun P := Finset.univ.sigma P
  left_inv T := by ext ⟨i, b⟩; simp
  right_inv P := by funext i; ext b; simp

def suppFam {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*} [∀ i, DecidableEq (β i)]
    (P : (i : α) → Finset (β i)) : Finset α :=
  Finset.univ.filter (fun i => P i ≠ ∅)

lemma fhatBoolB_sigmaCompose {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {y : (i : α) × β i → ℝ} (hy : ValidBias y)
    (f : (α → Bool) → Bool) (G : (i : α) → (β i → Bool) → Bool)
    (hx : ValidBias (fun i => expBoolB (fun b => y ⟨i, b⟩) (G i)))
    (P : (i : α) → Finset (β i)) :
    let x := fun i => expBoolB (fun b => y ⟨i, b⟩) (G i)
    fhatBoolB y (sigmaCompose f G) (finsetSigmaEquiv.symm P) =
      fhatBoolB x f (suppFam P) *
        ∏ i ∈ suppFam P, fhatBoolB (fun b => y ⟨i, b⟩) (G i) (P i) / Real.sqrt (1 - (x i) ^ 2) := by
  intro x
  have hcur : (fun z => boolSign (sigmaCompose f G z)) =
      fun z => ∑ U : Finset α, fhatBoolB x f U *
        ∏ i ∈ U, (boolSign (G i (fun b => z ⟨i, b⟩)) - x i) / Real.sqrt (1 - (x i) ^ 2) := by
    funext z
    have hinv := fourierB_inversion hx (fun w => boolSign (f w)) (fun i => G i (fun b => z ⟨i, b⟩))
    exact hinv.symm
  unfold fhatBoolB fhatB
  rw [hcur]
  simp_rw [Finset.sum_mul, expB_sum, mul_assoc, expB_smul]
  let curEquiv : ((i : α) × β i → Bool) ≃ ((i : α) → β i → Bool) :=
    ⟨fun h i b => h ⟨i, b⟩, fun g p => g p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  have hterm : ∀ U : Finset α,
      expB y (fun z => (∏ i ∈ U, (boolSign (G i (fun b => z ⟨i, b⟩)) - x i) /
          Real.sqrt (1 - (x i) ^ 2)) * chiB y (finsetSigmaEquiv.symm P) z) =
      if U = suppFam P then
        ∏ i ∈ U, fhatBoolB (fun b => y ⟨i, b⟩) (G i) (P i) / Real.sqrt (1 - (x i) ^ 2)
      else 0 := by
    intro U
    unfold expB
    rw [← Equiv.sum_comp curEquiv.symm]
    have hpt : ∀ w : (i : α) → β i → Bool,
        muB y (curEquiv.symm w) *
          ((∏ i ∈ U, (boolSign (G i (w i)) - x i) / Real.sqrt (1 - (x i) ^ 2)) *
           chiB y (finsetSigmaEquiv.symm P) (curEquiv.symm w)) =
        ∏ i : α, muB (fun b => y ⟨i, b⟩) (w i) *
          ((if i ∈ U then (boolSign (G i (w i)) - x i) / Real.sqrt (1 - (x i) ^ 2) else 1) *
           chiB (fun b => y ⟨i, b⟩) (P i) (w i)) := by
      intro w
      have hmu : muB y (curEquiv.symm w) = ∏ i : α, muB (fun b => y ⟨i, b⟩) (w i) := by
        unfold muB; rw [← Finset.univ_sigma_univ, Finset.prod_sigma]; rfl
      have hchi : chiB y (finsetSigmaEquiv.symm P) (curEquiv.symm w) =
          ∏ i : α, chiB (fun b => y ⟨i, b⟩) (P i) (w i) := by
        unfold chiB finsetSigmaEquiv; simp only [Equiv.coe_fn_symm_mk]
        rw [Finset.prod_sigma]; rfl
      have hU : ∏ i ∈ U, (boolSign (G i (w i)) - x i) / Real.sqrt (1 - (x i) ^ 2) =
          ∏ i : α, if i ∈ U then (boolSign (G i (w i)) - x i) / Real.sqrt (1 - (x i) ^ 2) else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
      rw [hmu, hchi, hU, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    change ∑ w : (i : α) → β i → Bool,
        muB y (curEquiv.symm w) *
          ((∏ i ∈ U, (boolSign (G i (w i)) - x i) / Real.sqrt (1 - (x i) ^ 2)) *
           chiB y (finsetSigmaEquiv.symm P) (curEquiv.symm w)) = _
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (i : α) (u : β i → Bool) =>
      muB (fun b => y ⟨i, b⟩) u *
        ((if i ∈ U then (boolSign (G i u) - x i) / Real.sqrt (1 - (x i) ^ 2) else 1) *
          chiB (fun b => y ⟨i, b⟩) (P i) u))]
    have hcoord : ∀ i : α,
        ∑ u : β i → Bool, muB (fun b => y ⟨i, b⟩) u *
          ((if i ∈ U then (boolSign (G i u) - x i) / Real.sqrt (1 - (x i) ^ 2) else 1) *
           chiB (fun b => y ⟨i, b⟩) (P i) u) =
        if (i ∈ U ↔ P i ≠ ∅) then
          if i ∈ U then fhatBoolB (fun b => y ⟨i, b⟩) (G i) (P i) / Real.sqrt (1 - (x i) ^ 2) else 1
        else 0 := by
      intro i
      have hyi : ValidBias (fun b => y ⟨i, b⟩) := fun b => hy ⟨i, b⟩
      by_cases hiU : i ∈ U <;> by_cases hPi : P i = ∅
      · simp only [hiU, hPi, ne_eq, not_true_eq_false, iff_false, ↓reduceIte,
          chiB_empty, mul_one]
        change expB (fun b => y ⟨i, b⟩) (fun u => (boolSign (G i u) - x i) / Real.sqrt (1 - (x i) ^ 2)) = 0
        simp_rw [div_eq_inv_mul, expB_smul, expB_sub, expB_const]
        change (Real.sqrt (1 - (x i) ^ 2))⁻¹ * (x i - x i) = 0; ring
      · simp only [hiU, hPi, ne_eq, not_false_eq_true, iff_self, ↓reduceIte]
        have hch0 : expB (fun b => y ⟨i, b⟩) (chiB (fun b => y ⟨i, b⟩) (P i)) = 0 := by
          have := chiB_orthonormal hyi (P i) ∅
          simp only [hPi, ↓reduceIte, chiB_empty, mul_one] at this; exact this
        change expB (fun b => y ⟨i, b⟩) (fun u =>
          ((boolSign (G i u) - x i) / Real.sqrt (1 - (x i) ^ 2)) * chiB (fun b => y ⟨i, b⟩) (P i) u) = _
        have hrw : ∀ u, ((boolSign (G i u) - x i) / Real.sqrt (1 - (x i) ^ 2)) *
            chiB (fun b => y ⟨i, b⟩) (P i) u =
            (Real.sqrt (1 - (x i) ^ 2))⁻¹ *
              (boolSign (G i u) * chiB (fun b => y ⟨i, b⟩) (P i) u -
               x i * chiB (fun b => y ⟨i, b⟩) (P i) u) := fun u => by ring
        simp_rw [hrw, expB_smul, expB_sub]
        rw [expB_smul, hch0, mul_zero, sub_zero, div_eq_inv_mul]; rfl
      · simp only [hiU, hPi, ne_eq, not_true_eq_false, iff_self, ↓reduceIte, chiB_empty,
          mul_one]
        exact sum_muB _
      · simp only [hiU, hPi, ne_eq, not_false_eq_true, false_iff, ↓reduceIte, one_mul]
        have := chiB_orthonormal hyi (P i) ∅
        simp only [hPi, ↓reduceIte, chiB_empty, mul_one] at this; exact this
    simp_rw [hcoord]
    by_cases hUS : U = suppFam P
    · subst hUS; simp only [↓reduceIte]
      rw [show (∏ i ∈ suppFam P, fhatBoolB (fun b => y ⟨i, b⟩) (G i) (P i) / Real.sqrt (1 - (x i) ^ 2)) =
          ∏ i : α, if i ∈ suppFam P then fhatBoolB (fun b => y ⟨i, b⟩) (G i) (P i) / Real.sqrt (1 - (x i) ^ 2) else 1 by
        rw [Finset.prod_ite_mem, Finset.univ_inter]]
      apply Finset.prod_congr rfl; intro i _
      have h1 : i ∈ suppFam P ↔ P i ≠ ∅ := by simp [suppFam]
      simp only [h1, iff_self, ↓reduceIte]
    · simp only [hUS, ↓reduceIte]
      have hex : ∃ i, ¬ (i ∈ U ↔ P i ≠ ∅) := by
        by_contra h; push Not at h
        apply hUS; ext i; simp [suppFam, h i, Finset.nonempty_iff_ne_empty]
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

theorem sigmaCompose_spec (C : ℝ) {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {y : (i : α) × β i → ℝ} (hy : ValidBias y)
    {f : (α → Bool) → Bool} {G : (i : α) → (β i → Bool) → Bool}
    (hf : IsMonotoneOn f) (hG : ∀ i, IsMonotoneOn (G i))
    (hx : ValidBias (fun i => expBoolB (fun b => y ⟨i, b⟩) (G i))) :
    let x := fun i => expBoolB (fun b => y ⟨i, b⟩) (G i)
    let yi := fun i b => y ⟨i, b⟩
    IsMonotoneOn (sigmaCompose f G) ∧
    expBoolB y (sigmaCompose f G) = expBoolB x f ∧
    (∀ i b, pivB y (sigmaCompose f G) ⟨i, b⟩ = pivB x f i * pivB (yi i) (G i) b) ∧
    psiB C y (sigmaCompose f G) = psiB C x f + ∑ i : α, pivB x f i * psiB C (yi i) (G i) := by
  intro x yi
  have hyi : ∀ i, ValidBias (yi i) := fun i b => hy ⟨i, b⟩
  have hmean : expBoolB y (sigmaCompose f G) = expBoolB x f := by
    unfold expBoolB; rw [← fhatB_empty, ← fhatB_empty]
    let P0 : (i : α) → Finset (β i) := fun _ => ∅
    have he : finsetSigmaEquiv.symm P0 = ∅ := by ext ⟨i, b⟩; simp [finsetSigmaEquiv, P0]
    have hs : suppFam P0 = ∅ := by ext i; simp [suppFam, P0]
    change fhatBoolB y (sigmaCompose f G) ∅ = fhatBoolB x f ∅
    rw [← he, fhatBoolB_sigmaCompose hy f G hx P0, hs]; simp only [Finset.prod_empty, mul_one]; rfl
  have hpiv : ∀ i b, pivB y (sigmaCompose f G) ⟨i, b⟩ = pivB x f i * pivB (yi i) (G i) b := by
    intro i b
    let P1 : (j : α) → Finset (β j) := fun j => if h : j = i then h ▸ ({b} : Finset (β i)) else ∅
    have he : finsetSigmaEquiv.symm P1 = {⟨i, b⟩} := by
      ext ⟨j, c⟩
      simp only [finsetSigmaEquiv, Equiv.coe_fn_symm_mk, Finset.mem_sigma, Finset.mem_univ,
        true_and, Finset.mem_singleton, P1]
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have hs : suppFam P1 = {i} := by
      ext j
      by_cases h : j = i
      · subst h; simp [suppFam, P1]
      · simp [suppFam, P1, h]
    have hf1 := fhatBoolB_sigmaCompose hy f G hx P1
    dsimp only at hf1
    rw [he, hs, Finset.prod_singleton] at hf1
    have hP1i : P1 i = {b} := by simp [P1]
    rw [hP1i] at hf1
    rw [fhatBoolB_singleton hy, fhatBoolB_singleton hx, fhatBoolB_singleton (hyi i)] at hf1
    have hsx := (validBias_sqrt_pos hx i).ne'
    have hsy := (validBias_sqrt_pos hy ⟨i, b⟩).ne'
    field_simp at hf1
    exact mul_left_cancel₀ hsy (by linarith)
  have hinf : infB y (sigmaCompose f G) = ∑ i : α, pivB x f i * infB (yi i) (G i) := by
    rw [infB_eq_sum_var_pivB hy (sigmaCompose_mono hf hG), ← Finset.univ_sigma_univ, Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro i _
    rw [infB_eq_sum_var_pivB (hyi i) (hG i), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _; rw [hpiv i b]; dsimp only [yi]; ring
  let q : (i : α) → Finset (β i) → ℝ :=
    fun i T => (fhatBoolB (yi i) (G i) T) ^ 2 / (1 - (x i) ^ 2)
  let NE : (i : α) → Finset (Finset (β i)) := fun i => Finset.univ.erase ∅
  have hq_nn : ∀ i T, 0 ≤ q i T := fun i T => div_nonneg (sq_nonneg _) (validBias_var_pos hx i).le
  have hq_sum : ∀ i, ∑ T ∈ NE i, q i T = 1 := by
    intro i
    have hv := validBias_var_pos hx i
    have hp := parsevalBoolB (hyi i) (G i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)] at hp
    have h0 : fhatBoolB (yi i) (G i) ∅ = x i := fhatB_empty _ _
    rw [h0] at hp
    simp only [q, ← Finset.sum_div, NE]
    rw [div_eq_one_iff_eq hv.ne']; linarith
  have hq_ent : ∀ i, ∑ T ∈ NE i, entH (q i T) = (entB (yi i) (G i) - etaB (x i)) / (1 - (x i) ^ 2) := by
    intro i
    have hv := validBias_var_pos hx i
    have hp := parsevalBoolB (hyi i) (G i)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)] at hp
    have h0 : fhatBoolB (yi i) (G i) ∅ = x i := fhatB_empty _ _
    rw [h0] at hp
    have hs := sum_entH_div (NE i) (fun T => (fhatBoolB (yi i) (G i) T) ^ 2) hv
      (fun T _ => sq_nonneg _) (by linarith)
    rw [show (∑ T ∈ NE i, entH (q i T)) = _ from hs]
    congr 1
    have he := entB (yi i) (G i)
    unfold entB etaB
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    simp_rw [entTerm_eq_entH, h0, NE]; ring
  have hent_fiber : ∀ S : Finset α,
      ∑ P ∈ Finset.univ.filter (fun P : (i : α) → Finset (β i) => suppFam P = S),
        entTerm (fhatBoolB y (sigmaCompose f G) (finsetSigmaEquiv.symm P)) =
      entTerm (fhatBoolB x f S) +
        (fhatBoolB x f S) ^ 2 * ∑ i ∈ S, ∑ T ∈ NE i, entH (q i T) := by
    intro S
    let box : Finset ((i : α) → Finset (β i)) :=
      Fintype.piFinset (fun i => if i ∈ S then NE i else {∅})
    have hbox : Finset.univ.filter (fun P : (i : α) → Finset (β i) => suppFam P = S) = box := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, box, Fintype.mem_piFinset,
        suppFam, Finset.ext_iff, NE]
      constructor
      · intro h i
        by_cases hS : i ∈ S
        · simp only [hS, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
          exact (h i).mpr hS
        · simp only [hS, ↓reduceIte, Finset.mem_singleton]
          exact Classical.byContradiction fun hn => hS ((h i).mp hn)
      · intro h i; have hi := h i; by_cases hS : i ∈ S <;> simp_all
    rw [hbox]
    have hterm : ∀ P ∈ box,
        entTerm (fhatBoolB y (sigmaCompose f G) (finsetSigmaEquiv.symm P)) =
        entH ((fhatBoolB x f S) ^ 2) * (∏ i ∈ S, q i (P i)) +
          (fhatBoolB x f S) ^ 2 * ∑ i ∈ S, (∏ j ∈ S.erase i, q j (P j)) * entH (q i (P i)) := by
      intro P hP
      have hsupp : suppFam P = S := by
        rw [← hbox] at hP; exact (Finset.mem_filter.mp hP).2
      rw [entTerm_eq_entH, fhatBoolB_sigmaCompose hy f G hx P, hsupp, mul_pow, ← Finset.prod_pow]
      have hqp : ∀ i ∈ S, (fhatBoolB (yi i) (G i) (P i) / Real.sqrt (1 - (x i) ^ 2)) ^ 2 =
          q i (P i) := fun i _ => by rw [div_pow, validBias_sqrt_sq hx i]
      rw [Finset.prod_congr rfl hqp,
          entH_mul (sq_nonneg _) (Finset.prod_nonneg (fun i _ => hq_nn i (P i))),
          entH_prod_exact S (fun i => q i (P i)) (fun i _ => hq_nn i (P i))]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hprod_sum : ∀ (g : (i : α) → Finset (β i) → ℝ),
        (∀ i ∉ S, g i ∅ = 1) →
        ∑ P ∈ box, ∏ i ∈ S, g i (P i) = ∏ i ∈ S, ∑ T ∈ NE i, g i T := by
      intro g hg
      have he1 : ∀ P ∈ box, ∏ i ∈ S, g i (P i) = ∏ i : α, g i (P i) := by
        intro P hP
        apply Finset.prod_subset (Finset.subset_univ S)
        intro i _ hi
        have hPi : P i ∈ (if i ∈ S then NE i else {∅}) := Fintype.mem_piFinset.mp hP i
        simp only [hi, ↓reduceIte, Finset.mem_singleton] at hPi
        rw [hPi, hg i hi]
      rw [Finset.sum_congr rfl he1, ← Finset.prod_univ_sum]
      symm; apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ S)
      · intro i hi
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        simp [hni, hg i hni]
      · intro i hi; simp [hi]
    have hp1 : ∑ P ∈ box, ∏ i ∈ S, q i (P i) = 1 := by
      have heq : ∀ P ∈ box, ∏ i ∈ S, q i (P i) = ∏ i ∈ S, (if i ∈ S then q i (P i) else 1) :=
        fun P _ => Finset.prod_congr rfl (fun i hi => by simp [hi])
      rw [Finset.sum_congr rfl heq,
          hprod_sum (fun i T => if i ∈ S then q i T else 1) (fun i hi => by simp [hi])]
      apply Finset.prod_eq_one; intro i hi; simp [hi, hq_sum i]
    have hp1' : ∑ P ∈ box, ∏ i ∈ S, q i (P i) = 1 := hp1
    have hp2 : ∑ P ∈ box, ∑ i ∈ S, (∏ j ∈ S.erase i, q j (P j)) * entH (q i (P i)) =
        ∑ i ∈ S, ∑ T ∈ NE i, entH (q i T) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i hi
      let g : (j : α) → Finset (β j) → ℝ :=
        fun j T => if j ∈ S then (if j = i then entH (q j T) else q j T) else 1
      have hge : ∀ P ∈ box, (∏ j ∈ S.erase i, q j (P j)) * entH (q i (P i)) = ∏ j ∈ S, g j (P j) := by
        intro P _
        rw [← Finset.mul_prod_erase S _ hi, mul_comm]
        congr 1
        · simp [g, hi]
        · apply Finset.prod_congr rfl; intro j hj
          simp [g, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj]
      rw [Finset.sum_congr rfl hge, hprod_sum g (fun j hj => by simp [g, hj])]
      rw [← Finset.mul_prod_erase S _ hi]
      have hrest : ∏ j ∈ S.erase i, ∑ T ∈ NE j, g j T = 1 := by
        apply Finset.prod_eq_one; intro j hj
        have : ∀ T ∈ NE j, g j T = q j T := fun T _ => by
          simp [g, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj]
        rw [Finset.sum_congr rfl this, hq_sum j]
      rw [hrest, mul_one]
      simp [g, hi]
    rw [hp1', mul_one, hp2, entTerm_eq_entH]
  have hent : entB y (sigmaCompose f G) =
      entB x f + ∑ i : α, pivB x f i * (entB (yi i) (G i) - etaB (x i)) := by
    unfold entB
    rw [← Equiv.sum_comp finsetSigmaEquiv.symm,
        ← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := suppFam)]
    simp_rw [hent_fiber, Finset.sum_add_distrib]
    congr 1
    have hm1 : ∀ S : Finset α, (fhatBoolB x f S) ^ 2 * ∑ i ∈ S, ∑ T ∈ NE i, entH (q i T) =
        ∑ i ∈ S, (fhatBoolB x f S) ^ 2 * ∑ T ∈ NE i, entH (q i T) :=
      fun S => Finset.mul_sum _ _ _
    simp_rw [hm1]
    have hsw : ∑ S : Finset α, ∑ i ∈ S, (fhatBoolB x f S) ^ 2 * ∑ T ∈ NE i, entH (q i T) =
        ∑ i : α, (∑ S ∈ Finset.univ.filter (fun S : Finset α => i ∈ S), (fhatBoolB x f S) ^ 2) *
          ∑ T ∈ NE i, entH (q i T) := by
      simp_rw [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro S _
      simp [Finset.sum_ite_mem]
    rw [hsw]
    apply Finset.sum_congr rfl; intro i _
    rw [sum_sq_mem_eq_var_pivB hx hf i, hq_ent i]
    have hv := (validBias_var_pos hx i).ne'
    change (1 - x i ^ 2) * pivB x f i * ((entB (yi i) (G i) - etaB (x i)) / (1 - x i ^ 2)) =
      pivB x f i * (entB (yi i) (G i) - etaB (x i))
    have hv' : 1 - x i ^ 2 ≠ 0 := hv
    field_simp
  refine ⟨sigmaCompose_mono hf hG, hmean, hpiv, ?_⟩
  have hsplit_sum : ∀ i : α,
      pivB x f i * (entB (yi i) (G i) - etaB (x i) - C * (infB (yi i) (G i) - 1 + x i ^ 2)) =
      pivB x f i * (entB (yi i) (G i) - etaB (x i)) -
        C * (pivB x f i * infB (yi i) (G i)) + C * ((1 - x i ^ 2) * pivB x f i) := by
    intro i; ring
  have hxe : ∀ i, expBoolB (yi i) (G i) = x i := fun _ => rfl
  simp only [psiB, hent, hinf, hmean, hxe]
  rw [infB_eq_sum_var_pivB hx hf]
  simp_rw [hsplit_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

def idGate : (Unit → Bool) → Bool := fun z => z ()

lemma idGate_spec (C b : ℝ) (hb : |b| < 1) :
    IsMonotoneOn idGate ∧
    expBoolB (fun _ => b) idGate = b ∧
    pivB (fun _ => b) idGate () = 1 ∧
    psiB C (fun _ => b) idGate = 0 := by
  have hvb : ValidBias (fun _ : Unit => b) := fun _ => hb
  have hm : IsMonotoneOn idGate := fun x y h => h ()
  have hex : expBoolB (fun _ => b) idGate = b := by
    unfold expBoolB expB muB idGate
    let e : Bool ≃ (Unit → Bool) :=
      ⟨fun c _ => c, fun f => f (), fun _ => rfl, fun f => by funext ⟨⟩; rfl⟩
    rw [← Equiv.sum_comp e]; simp [e, bitWt, boolSign]; ring
  have hp : pivB (fun _ => b) idGate () = 1 := by
    unfold pivB halfDiff idGate
    simp only [Function.update_self, boolSign, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((1 : ℝ) - -1) / 2 = 1 := by norm_num
    simp_rw [h1]; exact expB_const _ 1
  have hf1 := fhatBoolB_singleton hvb idGate ()
  rw [hp, mul_one] at hf1
  have hps : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  have hent : entB (fun _ => b) idGate = etaB b := by
    unfold entB; rw [hps, Finset.sum_pair (by decide)]
    rw [entTerm_eq_entH, entTerm_eq_entH, show fhatBoolB (fun _ => b) idGate ∅ = b from
      (fhatB_empty _ _).trans hex, hf1, validBias_sqrt_sq hvb ()]; rfl
  have hinf : infB (fun _ => b) idGate = 1 - b ^ 2 := by
    rw [infB_eq_sum_var_pivB hvb hm, Fintype.sum_unique, hp, mul_one]
  refine ⟨hm, hex, hp, ?_⟩
  simp only [psiB, hent, hinf, hex]; ring

end C71a

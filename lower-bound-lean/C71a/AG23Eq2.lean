module

public import C71a.AG23Core
public import C71a.PlainBound

@[expose] public section

namespace C71a


def optFinsetEquiv {β : Type*} [Fintype β] [DecidableEq β] :
    Finset (Option β) ≃ Bool × Finset β where
  toFun T := (decide (none ∈ T), Finset.univ.filter (fun b => some b ∈ T))
  invFun p := (if p.1 then {none} else ∅) ∪ p.2.image some
  left_inv T := by
    ext o; cases o with
    | none => by_cases h : none ∈ T <;> simp [h]
    | some b => by_cases h : none ∈ T <;> simp [h]
  right_inv p := by
    rcases p with ⟨h, S⟩
    cases h <;> exact Prod.ext (by simp) (by ext b; simp)

noncomputable def halfSum {β : Type*} (B : (Option β → Bool) → Bool) (z : β → Bool) : ℝ :=
  (boolSign (B (Option.elim' true z)) + boolSign (B (Option.elim' false z))) / 2

noncomputable def halfDiffOpt {β : Type*} (B : (Option β → Bool) → Bool) (z : β → Bool) : ℝ :=
  (boolSign (B (Option.elim' true z)) - boolSign (B (Option.elim' false z))) / 2

lemma boolSign_opt_split {β : Type*} (B : (Option β → Bool) → Bool) (u : Option β → Bool) :
    boolSign (B u) = halfSum B (u ∘ some) + boolSign (u none) * halfDiffOpt B (u ∘ some) := by
  have heq : u = Option.elim' (u none) (u ∘ some) := by funext o; cases o <;> rfl
  conv_lhs => rw [heq]
  cases hu : u none <;> simp [halfSum, halfDiffOpt, boolSign] <;> ring

lemma fhatB_opt_split {β : Type*} [Fintype β] [DecidableEq β]
    {x : ℝ} {y : β → ℝ} (hx : |x| < 1)
    (B : (Option β → Bool) → Bool) (b : Bool) (S : Finset β) :
    fhatBoolB (Option.elim' x y) B (optFinsetEquiv.symm (b, S)) =
      if b then Real.sqrt (1 - x ^ 2) * fhatB y (halfDiffOpt B) S
      else fhatB y (halfSum B) S + x * fhatB y (halfDiffOpt B) S := by
  let T := optFinsetEquiv.symm (b, S)
  let e : (Bool × (β → Bool)) ≃ (Option β → Bool) :=
    ⟨fun p o => Option.elim' p.1 p.2 o, fun u => (u none, u ∘ some),
     fun ⟨_, _⟩ => rfl, fun u => by funext o; cases o <;> rfl⟩
  have hv : 0 < 1 - x ^ 2 := by have := abs_lt.mp hx; nlinarith
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hv.le
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hpt : ∀ c : Bool, ∀ z : β → Bool,
      muB (Option.elim' x y) (e (c, z)) * (boolSign (B (e (c, z))) * chiB (Option.elim' x y) T (e (c, z))) =
      (bitWt x c * (if b then bitChi x c else 1)) * (muB y z * (halfSum B z * chiB y S z)) +
      (bitWt x c * (if b then bitChi x c else 1) * boolSign c) * (muB y z * (halfDiffOpt B z * chiB y S z)) := by
    intro c z
    have hmu : muB (Option.elim' x y) (e (c, z)) = bitWt x c * muB y z := by
      unfold muB; rw [Fintype.prod_option]; rfl
    have hchi : chiB (Option.elim' x y) T (e (c, z)) =
        (if b then bitChi x c else 1) * chiB y S z := by
      unfold chiB
      have hT : T = (if b then {none} else ∅) ∪ S.image some := rfl
      rw [hT, Finset.prod_union (by cases b <;> simp)]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_empty, one_mul,
          Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]; rfl
      · simp only [↓reduceIte, Finset.prod_singleton,
          Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]; rfl
    have hB := boolSign_opt_split B (e (c, z))
    have he1 : e (c, z) none = c := rfl
    have he2 : e (c, z) ∘ some = z := rfl
    rw [he1, he2] at hB
    rw [hmu, hchi, hB]; ring
  change ∑ u : Option β → Bool, muB (Option.elim' x y) u * (boolSign (B u) * chiB (Option.elim' x y) T u) = _
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_bool]
  change ((bitWt x true * (if b then bitChi x true else 1)) * fhatB y (halfSum B) S +
          (bitWt x false * (if b then bitChi x false else 1)) * fhatB y (halfSum B) S) +
         ((bitWt x true * (if b then bitChi x true else 1) * boolSign true) * fhatB y (halfDiffOpt B) S +
          (bitWt x false * (if b then bitChi x false else 1) * boolSign false) * fhatB y (halfDiffOpt B) S) = _
  cases b
  · have c1 : bitWt x true * 1 + bitWt x false * 1 = 1 := by simp [bitWt, boolSign]; ring
    have c2 : bitWt x true * 1 * boolSign true + bitWt x false * 1 * boolSign false = x := by
      simp [bitWt, boolSign]; ring
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [show bitWt x true * fhatB y (halfSum B) S + bitWt x false * fhatB y (halfSum B) S = (bitWt x true + bitWt x false) * fhatB y (halfSum B) S by ring,
        show bitWt x true * boolSign true * fhatB y (halfDiffOpt B) S + bitWt x false * boolSign false * fhatB y (halfDiffOpt B) S = (bitWt x true * boolSign true + bitWt x false * boolSign false) * fhatB y (halfDiffOpt B) S by ring,
        show bitWt x true + bitWt x false = 1 by linarith,
        show bitWt x true * boolSign true + bitWt x false * boolSign false = x by linarith, one_mul]
  · have c1 : bitWt x true * bitChi x true + bitWt x false * bitChi x false = 0 := by
      have := bitChi_mean hx; linarith
    have c2 : bitWt x true * bitChi x true * boolSign true +
              bitWt x false * bitChi x false * boolSign false = Real.sqrt (1 - x ^ 2) := by
      simp only [bitWt, bitChi, boolSign, Bool.false_eq_true, ↓reduceIte]; field_simp; nlinarith
    simp only [↓reduceIte]; rw [← add_mul, ← add_mul, c1, c2, zero_mul, zero_add]

lemma opt_mean_piv {β : Type*} [Fintype β] [DecidableEq β]
    {x : ℝ} {y : β → ℝ} (hx : |x| < 1) (hy : ValidBias y)
    (B : (Option β → Bool) → Bool) :
    pivB (Option.elim' x y) B none = fhatB y (halfDiffOpt B) ∅ ∧
    expBoolB (Option.elim' x y) B = fhatB y (halfSum B) ∅ + x * fhatB y (halfDiffOpt B) ∅ := by
  have hxy : ValidBias (Option.elim' x y) := by intro o; cases o <;> simp [hx, hy _]
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by have := abs_lt.mp hx; nlinarith)).ne'
  have h1 := fhatB_opt_split (y := y) hx B true ∅
  have hT1 : optFinsetEquiv.symm (true, (∅ : Finset β)) = {none} := by ext o; cases o <;> simp [optFinsetEquiv]
  rw [hT1, fhatBoolB_singleton hxy B none] at h1
  simp only [↓reduceIte, Option.elim'_none] at h1
  have h0 := fhatB_opt_split (y := y) hx B false ∅
  have hT0 : optFinsetEquiv.symm (false, (∅ : Finset β)) = ∅ := by ext o; cases o <;> simp [optFinsetEquiv]
  rw [hT0] at h0
  simp only [Bool.false_eq_true, ↓reduceIte] at h0
  exact ⟨mul_left_cancel₀ hs h1, (fhatB_empty _ _).symm.trans h0⟩

lemma validBias_elim_sum {α : Type*} {β : α → Type*} {x : α → ℝ} {y : (i : α) × β i → ℝ}
    (hx : ValidBias x) (hy : ValidBias y) : ValidBias (Sum.elim x y) := by
  intro w; cases w <;> simp [hx _, hy _]

lemma validBias_elim_opt {β : Type*} {x : ℝ} {y : β → ℝ} (hx : |x| < 1) (hy : ValidBias y) :
    ValidBias (Option.elim' x y) := by
  intro o; cases o <;> simp [hx, hy _]

def agFinsetEquiv {β : Fin 9 → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] :
    Finset (Fin 9 ⊕ (i : Fin 9) × β i) ≃ Finset (Fin 9) × ((i : Fin 9) → Finset (β i)) where
  toFun U := (Finset.univ.filter (fun i => Sum.inl i ∈ U),
              fun i => Finset.univ.filter (fun b => Sum.inr ⟨i, b⟩ ∈ U))
  invFun p := p.1.image Sum.inl ∪ (finsetSigmaEquiv.symm p.2).image Sum.inr
  left_inv U := by
    ext w; cases w with
    | inl i => simp
    | inr p => rcases p with ⟨i, b⟩; simp [finsetSigmaEquiv]
  right_inv p := by
    rcases p with ⟨S, P⟩
    apply Prod.ext
    · ext i; simp
    · funext i; ext b; simp [finsetSigmaEquiv]

lemma fhatB_sum_factor {β : Fin 9 → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (x : Fin 9 → ℝ) (y : (i : Fin 9) × β i → ℝ)
    (F : (Fin 9 → Bool) → ℝ) (G : (i : Fin 9) → (β i → Bool) → ℝ)
    (S : Finset (Fin 9)) (P : (i : Fin 9) → Finset (β i)) :
    fhatB (Sum.elim x y) (fun w => F (fun i => w (Sum.inl i)) * ∏ i : Fin 9, G i (fun b => w (Sum.inr ⟨i, b⟩)))
        (agFinsetEquiv.symm (S, P)) =
      fhatB x F S * ∏ i : Fin 9, fhatB (fun b => y ⟨i, b⟩) (G i) (P i) := by
  let e : ((Fin 9 → Bool) × ((i : Fin 9) → β i → Bool)) ≃ (Fin 9 ⊕ (i : Fin 9) × β i → Bool) :=
    ⟨fun p w => match w with | Sum.inl i => p.1 i | Sum.inr ⟨i, b⟩ => p.2 i b,
     fun w => (fun i => w (Sum.inl i), fun i b => w (Sum.inr ⟨i, b⟩)),
     fun ⟨_, _⟩ => rfl, fun w => funext fun q => by cases q with | inl _ => rfl | inr _ => rfl⟩
  unfold fhatB expB
  rw [← Equiv.sum_comp e]; dsimp only
  have hpt : ∀ p : (Fin 9 → Bool) × ((i : Fin 9) → β i → Bool),
      muB (Sum.elim x y) (e p) * ((F p.1 * ∏ i : Fin 9, G i (p.2 i)) *
        chiB (Sum.elim x y) (agFinsetEquiv.symm (S, P)) (e p)) =
      (muB x p.1 * (F p.1 * chiB x S p.1)) *
        ∏ i : Fin 9, (muB (fun b => y ⟨i, b⟩) (p.2 i) * (G i (p.2 i) * chiB (fun b => y ⟨i, b⟩) (P i) (p.2 i))) := by
    intro ⟨z, u⟩
    have hmu : muB (Sum.elim x y) (e (z, u)) = muB x z * ∏ i : Fin 9, muB (fun b => y ⟨i, b⟩) (u i) := by
      unfold muB; rw [Fintype.prod_sum_type, ← Finset.univ_sigma_univ, Finset.prod_sigma]; rfl
    have hchi : chiB (Sum.elim x y) (agFinsetEquiv.symm (S, P)) (e (z, u)) =
        chiB x S z * ∏ i : Fin 9, chiB (fun b => y ⟨i, b⟩) (P i) (u i) := by
      change ∏ w ∈ S.image Sum.inl ∪ (Finset.univ.sigma P).image Sum.inr, bitChi (Sum.elim x y w) (e (z, u) w) = _
      rw [Finset.prod_union (by simp [Finset.disjoint_left]),
          Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h),
          Finset.prod_sigma]; rfl
    rw [hmu, hchi]
    have hpm : (∏ i : Fin 9, muB (fun b => y ⟨i, b⟩) (u i)) *
        (∏ i : Fin 9, G i (u i)) * (∏ i : Fin 9, chiB (fun b => y ⟨i, b⟩) (P i) (u i)) =
        ∏ i : Fin 9, (muB (fun b => y ⟨i, b⟩) (u i) * (G i (u i) * chiB (fun b => y ⟨i, b⟩) (P i) (u i))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => by ring)
    dsimp only; rw [← hpm]; ring
  rw [Fintype.sum_prod_type]
  have h1 : ∀ z : Fin 9 → Bool,
      ∑ u : (i : Fin 9) → β i → Bool,
        muB (Sum.elim x y) (e (z, u)) * ((F (fun i => e (z, u) (Sum.inl i)) * ∏ i, G i (fun b => e (z, u) (Sum.inr ⟨i, b⟩))) *
          chiB (Sum.elim x y) (agFinsetEquiv.symm (S, P)) (e (z, u))) =
      (muB x z * (F z * chiB x S z)) *
        ∑ u : (i : Fin 9) → β i → Bool,
          ∏ i, muB (fun b => y ⟨i, b⟩) (u i) * (G i (u i) * chiB (fun b => y ⟨i, b⟩) (P i) (u i)) := by
    intro z; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun u _ => hpt (z, u))
  rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun (i : Fin 9) (v : β i → Bool) =>
    muB (fun b => y ⟨i, b⟩) v * (G i v * chiB (fun b => y ⟨i, b⟩) (P i) v))]

lemma fhatB_indEdge_mul_coord {x : Fin 9 → ℝ} (hx : ValidBias x) (i : Fin 9)
    (c0 c1 : ℝ) (S : Finset (Fin 9)) :
    fhatB x (fun z => indEdgeR i z * (c0 + boolSign (z i) * c1)) S =
      fhatB x (indEdgeR i) (S.erase i) *
        (if i ∈ S then Real.sqrt (1 - (x i) ^ 2) * c1 else c0 + x i * c1) := by
  let g : Bool → ℝ := fun b => (c0 + boolSign b * c1) * (if i ∈ S then bitChi (x i) b else 1)
  have hrew : ∀ z : Fin 9 → Bool,
      indEdgeR i z * (c0 + boolSign (z i) * c1) * chiB x S z =
      (indEdgeR i z * chiB x (S.erase i) z) * g (z i) := by
    intro z; simp only [g]
    by_cases hi : i ∈ S
    · have hS : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
      conv_lhs => rw [hS]
      rw [chiB_insert x (Finset.notMem_erase i S)]; simp only [hi, ↓reduceIte]; ring
    · rw [Finset.erase_eq_of_notMem hi]; simp only [hi, ↓reduceIte]; ring
  unfold fhatB; simp_rw [hrew]
  rw [expB_coord_indep i (fun z => indEdgeR i z * chiB x (S.erase i) z) (fun z b => by
    unfold indEdgeR chiB; rw [onEdge_indep_i]
    congr 1; apply Finset.prod_congr rfl; intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]) g, mul_comm]
  congr 1
  have hv := validBias_var_pos hx i
  have hs := (validBias_sqrt_pos hx i).ne'
  have hsq := validBias_sqrt_sq hx i
  simp only [g]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, bitWt, bitChi, boolSign, Bool.false_eq_true]; field_simp; rw [hsq]; ring
  · simp only [hi, ↓reduceIte, bitWt, boolSign, Bool.false_eq_true]; ring

lemma fhatBoolB_agInject {β : Fin 9 → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {x : Fin 9 → ℝ} {y : (i : Fin 9) × β i → ℝ} (hx : ValidBias x) (hy : ValidBias y)
    (B : (i : Fin 9) → (Option (β i) → Bool) → Bool)
    (S : Finset (Fin 9)) (P : (i : Fin 9) → Finset (β i)) :
    let yi := fun i b => y ⟨i, b⟩
    let bi := fun i => Option.elim' (x i) (yi i)
    let t := fun i => fhatB (yi i) (halfSum (B i)) ∅
    let a := fun i => fhatB (yi i) (halfDiffOpt (B i)) ∅
    fhatBoolB (Sum.elim x y) (agInject B) (agFinsetEquiv.symm (S, P)) =
      if suppFam P = ∅ then fhatB x (coreCond t a) S
      else ∑ i : Fin 9, if suppFam P = {i} then
        fhatB x (indEdgeR i) (S.erase i) *
          fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (decide (i ∈ S), P i))
        else 0 := by
  intro yi bi t a
  have hyi : ∀ i, ValidBias (yi i) := fun i b => hy ⟨i, b⟩
  have hP0 : ∀ i, P i ≠ ∅ → fhatB (yi i) (fun _ => 1) (P i) = 0 := by
    intro i hne
    have := chiB_orthonormal (hyi i) (P i) ∅
    simp only [hne, ↓reduceIte, chiB_empty, mul_one] at this
    simpa [fhatB] using this
  have hP1 : ∀ i, P i = ∅ → fhatB (yi i) (fun _ => 1) (P i) = 1 := by
    intro i he; simp only [he, fhatB, expB, chiB, Finset.prod_empty, mul_one]; exact sum_muB (yi i)
  have hexp : ∀ w : Fin 9 ⊕ (i : Fin 9) × β i → Bool,
      boolSign (agInject B w) =
      ((coreL (fun i => w (Sum.inl i)) : ℝ) * ∏ _i : Fin 9, (1 : ℝ)) +
      ∑ i : Fin 9,
        ((indEdgeR i (fun j => w (Sum.inl j)) *
            ∏ j : Fin 9, if j = i then halfSum (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1) +
         ((indEdgeR i (fun j => w (Sum.inl j)) * boolSign (w (Sum.inl i))) *
            ∏ j : Fin 9, if j = i then halfDiffOpt (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1)) := by
    intro w
    rw [boolSign_agInject B w, Finset.prod_const_one, mul_one]
    congr 1; apply Finset.sum_congr rfl; intro i _
    have hs1 := boolSign_opt_split (B i) (fun | none => w (Sum.inl i) | some b => w (Sum.inr ⟨i, b⟩))
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold indEdgeR
    have hs1' : boolSign (B i (fun | none => w (Sum.inl i) | some b => w (Sum.inr ⟨i, b⟩))) =
        halfSum (B i) (fun b => w (Sum.inr ⟨i, b⟩)) +
        boolSign (w (Sum.inl i)) * halfDiffOpt (B i) (fun b => w (Sum.inr ⟨i, b⟩)) := hs1
    exact (congrArg ((if (onEdge i fun i => w (Sum.inl i)) = true then (1 : ℝ) else 0) * ·) hs1').trans (by ring)
  unfold fhatBoolB; simp_rw [hexp]
  rw [fhatB_add, fhatB_sum]
  simp_rw [fhatB_add]
  have hL := fhatB_sum_factor x y (fun z => (coreL z : ℝ)) (fun _ _ => 1) S P
  have hA : ∀ i : Fin 9,
      fhatB (Sum.elim x y) (fun w => indEdgeR i (fun j => w (Sum.inl j)) *
        ∏ j : Fin 9, (if j = i then halfSum (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1))
        (agFinsetEquiv.symm (S, P)) =
      fhatB x (indEdgeR i) S *
        ∏ j : Fin 9, if j = i then fhatB (yi i) (halfSum (B i)) (P i) else fhatB (yi j) (fun _ => 1) (P j) := by
    intro i
    let G : (j : Fin 9) → (β j → Bool) → ℝ := fun j v => if h : j = i then halfSum (B i) (h ▸ v) else 1
    have h1 := fhatB_sum_factor x y (indEdgeR i) G S P
    have heq1 : ∀ w : Fin 9 ⊕ (k : Fin 9) × β k → Bool,
        (∏ j : Fin 9, G j (fun b => w (Sum.inr ⟨j, b⟩))) =
        ∏ j : Fin 9, if j = i then halfSum (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1 := by
      intro w; apply Finset.prod_congr rfl; intro j _
      by_cases hj : j = i
      · subst hj; simp [G]
      · simp [G, hj]
    have heq2 : ∀ j : Fin 9, fhatB (yi j) (G j) (P j) =
        if j = i then fhatB (yi i) (halfSum (B i)) (P i) else fhatB (yi j) (fun _ => 1) (P j) := by
      intro j; by_cases hj : j = i
      · subst hj; simp [G]
      · simp [G, hj]
    have h1' : fhatB (Sum.elim x y) (fun w => indEdgeR i (fun j => w (Sum.inl j)) *
        ∏ j : Fin 9, if j = i then halfSum (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1)
        (agFinsetEquiv.symm (S, P)) =
      fhatB x (indEdgeR i) S * ∏ j : Fin 9, fhatB (yi j) (G j) (P j) := by
      convert h1 using 2; funext w; rw [heq1 w]
    rw [h1']; congr 1; exact Finset.prod_congr rfl (fun j _ => heq2 j)
  have hD : ∀ i : Fin 9,
      fhatB (Sum.elim x y) (fun w => (indEdgeR i (fun j => w (Sum.inl j)) * boolSign (w (Sum.inl i))) *
        ∏ j : Fin 9, (if j = i then halfDiffOpt (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1))
        (agFinsetEquiv.symm (S, P)) =
      fhatB x (fun z => indEdgeR i z * boolSign (z i)) S *
        ∏ j : Fin 9, if j = i then fhatB (yi i) (halfDiffOpt (B i)) (P i) else fhatB (yi j) (fun _ => 1) (P j) := by
    intro i
    let G : (j : Fin 9) → (β j → Bool) → ℝ := fun j v => if h : j = i then halfDiffOpt (B i) (h ▸ v) else 1
    have h1 := fhatB_sum_factor x y (fun z => indEdgeR i z * boolSign (z i)) G S P
    have heq1 : ∀ w : Fin 9 ⊕ (k : Fin 9) × β k → Bool,
        (∏ j : Fin 9, G j (fun b => w (Sum.inr ⟨j, b⟩))) =
        ∏ j : Fin 9, if j = i then halfDiffOpt (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1 := by
      intro w; apply Finset.prod_congr rfl; intro j _
      by_cases hj : j = i
      · subst hj; simp [G]
      · simp [G, hj]
    have heq2 : ∀ j : Fin 9, fhatB (yi j) (G j) (P j) =
        if j = i then fhatB (yi i) (halfDiffOpt (B i)) (P i) else fhatB (yi j) (fun _ => 1) (P j) := by
      intro j; by_cases hj : j = i
      · subst hj; simp [G]
      · simp [G, hj]
    have h1' : fhatB (Sum.elim x y) (fun w => (indEdgeR i (fun j => w (Sum.inl j)) * boolSign (w (Sum.inl i))) *
        ∏ j : Fin 9, if j = i then halfDiffOpt (B i) (fun b => w (Sum.inr ⟨i, b⟩)) else 1)
        (agFinsetEquiv.symm (S, P)) =
      fhatB x (fun z => indEdgeR i z * boolSign (z i)) S * ∏ j : Fin 9, fhatB (yi j) (G j) (P j) := by
      convert h1 using 2; funext w; rw [heq1 w]
    rw [h1']; congr 1; exact Finset.prod_congr rfl (fun j _ => heq2 j)
  simp_rw [hL, hA, hD]
  by_cases hsem : suppFam P = ∅
  · have hall : ∀ i, P i = ∅ := by
      intro i; by_contra hne
      have : i ∈ suppFam P := by simp [suppFam, hne]
      rw [hsem] at this; exact Finset.notMem_empty i this
    simp only [hsem, ↓reduceIte]
    have hp1 : ∏ i : Fin 9, fhatB (yi i) (fun _ => 1) (P i) = 1 :=
      Finset.prod_eq_one (fun i _ => hP1 i (hall i))
    have hpA : ∀ i, (∏ j : Fin 9, if j = i then fhatB (yi i) (halfSum (B i)) (P i)
        else fhatB (yi j) (fun _ => 1) (P j)) = t i := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, hall i]
      rw [Finset.prod_eq_one (fun j hj => by simp [Finset.ne_of_mem_erase hj, hP1 j (hall j)]), mul_one]
    have hpD : ∀ i, (∏ j : Fin 9, if j = i then fhatB (yi i) (halfDiffOpt (B i)) (P i)
        else fhatB (yi j) (fun _ => 1) (P j)) = a i := by
      intro i
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, hall i]
      rw [Finset.prod_eq_one (fun j hj => by simp [Finset.ne_of_mem_erase hj, hP1 j (hall j)]), mul_one]
    rw [show (∏ i : Fin 9, fhatB (fun b => y ⟨i, b⟩) (fun _ => 1) (P i)) = 1 from hp1, mul_one]
    simp_rw [hpA, hpD]
    unfold coreCond; rw [fhatB_add, fhatB_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _
    have : ∀ z, indEdgeR i z * (t i + a i * boolSign (z i)) =
        t i * indEdgeR i z + a i * (indEdgeR i z * boolSign (z i)) := fun z => by ring
    simp_rw [this, fhatB_add, fhatB_smul]; ring
  · simp only [hsem, ↓reduceIte]
    have hp0 : ∏ i : Fin 9, fhatB (yi i) (fun _ => 1) (P i) = 0 := by
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hsem
      exact Finset.prod_eq_zero (Finset.mem_univ j) (hP0 j (Finset.mem_filter.mp hj).2)
    rw [hp0, mul_zero, zero_add]
    apply Finset.sum_congr rfl; intro i _
    by_cases hsi : suppFam P = {i}
    · have hother : ∀ j, j ≠ i → P j = ∅ := by
        intro j hji; by_contra hne
        have : j ∈ suppFam P := by simp [suppFam, hne]
        rw [hsi, Finset.mem_singleton] at this; exact hji this
      simp only [hsi, ↓reduceIte]
      have hpA : (∏ j : Fin 9, if j = i then fhatB (yi i) (halfSum (B i)) (P i)
          else fhatB (yi j) (fun _ => 1) (P j)) = fhatB (yi i) (halfSum (B i)) (P i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        rw [Finset.prod_eq_one (fun j hj => by simp [Finset.ne_of_mem_erase hj, hP1 j (hother j (Finset.ne_of_mem_erase hj))]), mul_one]
      have hpD : (∏ j : Fin 9, if j = i then fhatB (yi i) (halfDiffOpt (B i)) (P i)
          else fhatB (yi j) (fun _ => 1) (P j)) = fhatB (yi i) (halfDiffOpt (B i)) (P i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        rw [Finset.prod_eq_one (fun j hj => by simp [Finset.ne_of_mem_erase hj, hP1 j (hother j (Finset.ne_of_mem_erase hj))]), mul_one]
      rw [hpA, hpD]
      have hc := fhatB_indEdge_mul_coord hx i (fhatB (yi i) (halfSum (B i)) (P i))
        (fhatB (yi i) (halfDiffOpt (B i)) (P i)) S
      have hlin : fhatB x (indEdgeR i) S * fhatB (yi i) (halfSum (B i)) (P i) +
          fhatB x (fun z => indEdgeR i z * boolSign (z i)) S * fhatB (yi i) (halfDiffOpt (B i)) (P i) =
          fhatB x (fun z => indEdgeR i z * (fhatB (yi i) (halfSum (B i)) (P i) +
            boolSign (z i) * fhatB (yi i) (halfDiffOpt (B i)) (P i))) S := by
        have : ∀ z, indEdgeR i z * (fhatB (yi i) (halfSum (B i)) (P i) +
            boolSign (z i) * fhatB (yi i) (halfDiffOpt (B i)) (P i)) =
            fhatB (yi i) (halfSum (B i)) (P i) * indEdgeR i z +
            fhatB (yi i) (halfDiffOpt (B i)) (P i) * (indEdgeR i z * boolSign (z i)) := fun z => by ring
        simp_rw [this, fhatB_add, fhatB_smul]; ring
      have hsp := fhatB_opt_split (y := yi i) (hx i) (B i) (decide (i ∈ S)) (P i)
      rw [hlin, hc]; change fhatB x (indEdgeR i) (S.erase i) * _ = fhatB x (indEdgeR i) (S.erase i) * fhatBoolB (Option.elim' (x i) (yi i)) (B i) (optFinsetEquiv.symm (decide (i ∈ S), P i))
      rw [hsp]; by_cases hiS : i ∈ S <;> simp [hiS]
    · simp only [hsi, ↓reduceIte]
      have hex : ∃ j, j ≠ i ∧ P j ≠ ∅ := by
        by_contra hall; push Not at hall
        apply hsi; ext j
        by_cases hji : j = i
        · subst hji; simp only [suppFam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
          by_contra he
          apply hsem; ext k; simp only [suppFam, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
          by_cases hki : k = j
          · exact hki ▸ he
          · exact hall k hki
        · simp [suppFam, hji, hall j hji]
      obtain ⟨j, hji, hne⟩ := hex
      have hz1 := Finset.prod_eq_zero (Finset.mem_univ j)
        (f := fun k => if k = i then fhatB (yi i) (halfSum (B i)) (P i) else fhatB (yi k) (fun _ => 1) (P k))
        (by simp [hji, hP0 j hne])
      have hz2 := Finset.prod_eq_zero (Finset.mem_univ j)
        (f := fun k => if k = i then fhatB (yi i) (halfDiffOpt (B i)) (P i) else fhatB (yi k) (fun _ => 1) (P k))
        (by simp [hji, hP0 j hne])
      rw [hz1, hz2]; ring

theorem agInject_spec (C : ℝ) {β : Fin 9 → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {x : Fin 9 → ℝ} {y : (i : Fin 9) × β i → ℝ} (hx : ValidBias x) (hy : ValidBias y)
    {B : (i : Fin 9) → (Option (β i) → Bool) → Bool} (hB : ∀ i, IsMonotoneOn (B i)) :
    let yi : (i : Fin 9) → β i → ℝ := fun i b => y ⟨i, b⟩
    let bi : (i : Fin 9) → Option (β i) → ℝ := fun i => Option.elim' (x i) (yi i)
    let a : Fin 9 → ℝ := fun i => pivB (bi i) (B i) none
    let z : Fin 9 → ℝ := fun i => expBoolB (bi i) (B i)
    let t : Fin 9 → ℝ := fun i => z i - a i * x i
    let K : (Fin 9 → Bool) → ℝ := coreCond t a
    let M : ℝ := expB x K
    let v : Fin 9 → ℝ := fun i => 1 - (x i) ^ 2
    let P : Fin 9 → ℝ := fun i => fhatB x K {i} / Real.sqrt (v i)
    let psiCore : ℝ :=
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB x K S)) -
      entH (1 - M ^ 2) - C * ((∑ i : Fin 9, v i * P i) - 1 + M ^ 2)
    expBoolB (Sum.elim x y) (agInject B) = M ∧
    (∀ i : Fin 9, pivB (Sum.elim x y) (agInject B) (Sum.inl i) = P i) ∧
    (∀ (i : Fin 9) (b : β i), pivB (Sum.elim x y) (agInject B) (Sum.inr ⟨i, b⟩) =
      edgeQ x i * pivB (bi i) (B i) (some b)) ∧
    psiB C (Sum.elim x y) (agInject B) =
      psiCore + ∑ i : Fin 9, edgeQ x i * privTerm C (z i) (a i) (psiB C (bi i) (B i)) (x i) (edgeEstar x i) := by
  intro yi bi a z t K M v P psiCore
  have hyi : ∀ i, ValidBias (yi i) := fun i b => hy ⟨i, b⟩
  have hbi : ∀ i, ValidBias (bi i) := fun i => validBias_elim_opt (hx i) (hyi i)
  have hxy : ValidBias (Sum.elim x y) := validBias_elim_sum hx hy
  have ha_eq : ∀ i, a i = fhatB (yi i) (halfDiffOpt (B i)) ∅ := fun i => (opt_mean_piv (hx i) (hyi i) (B i)).1
  have ht_eq : ∀ i, t i = fhatB (yi i) (halfSum (B i)) ∅ := by
    intro i; have h := opt_mean_piv (hx i) (hyi i) (B i)
    have h1 : z i = fhatB (yi i) (halfSum (B i)) ∅ + x i * a i := by
      dsimp only [z, a, bi]; rw [h.2, h.1]
    simp only [t]; linarith
  have hK_eq : K = coreCond (fun i => fhatB (yi i) (halfSum (B i)) ∅)
      (fun i => fhatB (yi i) (halfDiffOpt (B i)) ∅) := by
    simp only [K, ← ht_eq, ← ha_eq]
  have hfhat := fun S Q => by
    have h := fhatBoolB_agInject hx hy B S Q
    dsimp only at h; rw [← hK_eq] at h; exact h
  have hmean : expBoolB (Sum.elim x y) (agInject B) = M := by
    have h := hfhat ∅ (fun _ => ∅)
    have h1 : agFinsetEquiv.symm (∅, (fun i : Fin 9 => (∅ : Finset (β i)))) = ∅ := by
      ext w; cases w with | inl _ => simp [agFinsetEquiv] | inr p => rcases p with ⟨_, _⟩; simp [agFinsetEquiv, finsetSigmaEquiv]
    have h2 : suppFam (fun i : Fin 9 => (∅ : Finset (β i))) = ∅ := by ext i; simp [suppFam]
    rw [h1, h2] at h; simp only [↓reduceIte] at h
    exact (fhatB_empty _ _).symm.trans (h.trans (fhatB_empty _ _))
  have hpiv_c : ∀ i : Fin 9, pivB (Sum.elim x y) (agInject B) (Sum.inl i) = P i := by
    intro i
    have h := hfhat {i} (fun _ => ∅)
    have h1 : agFinsetEquiv.symm ({i}, (fun j : Fin 9 => (∅ : Finset (β j)))) = {Sum.inl i} := by
      ext w; cases w with | inl j => simp [agFinsetEquiv] | inr p => rcases p with ⟨_, _⟩; simp [agFinsetEquiv, finsetSigmaEquiv]
    have h2 : suppFam (fun i : Fin 9 => (∅ : Finset (β i))) = ∅ := by ext j; simp [suppFam]
    rw [h1, h2, fhatBoolB_singleton hxy] at h; simp only [↓reduceIte, Sum.elim_inl] at h
    have hs := (validBias_sqrt_pos hx i).ne'
    simp only [P, v]; rw [eq_div_iff hs, mul_comm]; exact h
  have hpiv_p : ∀ (i : Fin 9) (b : β i), pivB (Sum.elim x y) (agInject B) (Sum.inr ⟨i, b⟩) =
      edgeQ x i * pivB (bi i) (B i) (some b) := by
    intro i b
    let Q1 : (j : Fin 9) → Finset (β j) := fun j => if he : j = i then he ▸ ({b} : Finset (β i)) else ∅
    have h1 : agFinsetEquiv.symm (∅, Q1) = {Sum.inr ⟨i, b⟩} := by
      ext w; cases w with
      | inl _ => simp [agFinsetEquiv]
      | inr p =>
        rcases p with ⟨j, c⟩
        simp only [agFinsetEquiv, finsetSigmaEquiv, Equiv.coe_fn_symm_mk, Finset.image_empty,
          Finset.empty_union, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
          Sum.inr.injEq, Finset.mem_singleton, Q1]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    have h2 : suppFam Q1 = {i} := by
      ext j; by_cases hj : j = i
      · subst hj; simp [suppFam, Q1]
      · simp [suppFam, Q1, hj]
    have hne : suppFam Q1 ≠ ∅ := by rw [h2]; exact Finset.singleton_ne_empty i
    have h := hfhat ∅ Q1
    rw [h1, h2] at h
    simp only [Finset.singleton_ne_empty, ↓reduceIte, Finset.singleton_inj, Finset.erase_empty,
      Finset.notMem_empty, decide_false] at h
    rw [Finset.sum_ite_eq Finset.univ i] at h
    simp only [Finset.mem_univ, ↓reduceIte] at h
    have hQ1i : Q1 i = {b} := by simp [Q1]
    have hopt : optFinsetEquiv.symm (false, {b}) = {some b} := by ext o; cases o <;> simp [optFinsetEquiv]
    have he0 : fhatB x (indEdgeR i) ∅ = edgeQ x i := by simp [fhatB_indEdge hx i ∅]
    rw [hQ1i, hopt, he0, fhatBoolB_singleton hxy, fhatBoolB_singleton (hbi i)] at h
    simp only [Sum.elim_inr, bi, Option.elim'_some, yi] at h
    have hs := (validBias_sqrt_pos hy ⟨i, b⟩).ne'
    exact mul_left_cancel₀ hs (by linarith)
  have hinf : infB (Sum.elim x y) (agInject B) =
      (∑ i : Fin 9, v i * P i) + ∑ i : Fin 9, edgeQ x i * (infB (bi i) (B i) - v i * a i) := by
    rw [infB_eq_sum_var_pivB hxy (agInject_mono hB), Fintype.sum_sum_type, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; simp only [Sum.elim_inl, hpiv_c i, v]
    · apply Finset.sum_congr rfl; intro i _
      have hBi := infB_eq_sum_var_pivB (hbi i) (hB i)
      rw [Fintype.sum_option] at hBi
      simp only [Sum.elim_inr, hpiv_p i, bi, Option.elim'_none, Option.elim'_some, yi, v, a] at hBi ⊢
      have hsum_eq : ∑ b : β i, (1 - y ⟨i, b⟩ ^ 2) * (edgeQ x i * pivB (bi i) (B i) (some b)) =
          edgeQ x i * ∑ b : β i, (1 - y ⟨i, b⟩ ^ 2) * pivB (bi i) (B i) (some b) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      rw [hsum_eq, show infB (bi i) (B i) = (1 - x i ^ 2) * pivB (bi i) (B i) none +
          ∑ b : β i, (1 - y ⟨i, b⟩ ^ 2) * pivB (bi i) (B i) (some b) from hBi]; ring
  let Q0 : (i : Fin 9) → Finset (β i) := fun _ => ∅
  have hsupp_split : entB (Sum.elim x y) (agInject B) =
      (∑ S : Finset (Fin 9), entTerm (fhatB x K S)) +
      ∑ i : Fin 9, ∑ S : Finset (Fin 9), ∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
        entTerm (fhatB x (indEdgeR i) (S.erase i) *
          fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (decide (i ∈ S), T))) := by
    unfold entB
    rw [← Equiv.sum_comp agFinsetEquiv.symm, Fintype.sum_prod_type]
    rw [← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ ×ˢ Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (g := fun p : Finset (Fin 9) × ((i : Fin 9) → Finset (β i)) => suppFam p.2)]
    let sing : Finset (Finset (Fin 9)) := Finset.univ.image (fun i : Fin 9 => ({i} : Finset (Fin 9)))
    have h0_notin : (∅ : Finset (Fin 9)) ∉ sing := by simp [sing]
    have hsub : insert ∅ sing ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert h0_notin, Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
      congr 1
      · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ⟨S1, P1⟩ h1 ⟨S2, P2⟩ h2 hS; dsimp only at hS; subst hS
          refine Prod.ext rfl (funext fun i => ?_)
          have e1 : P1 i = ∅ := by by_contra hn; exact Finset.notMem_empty i ((Finset.mem_filter.mp h1).2 ▸ by simp [suppFam, hn])
          have e2 : P2 i = ∅ := by by_contra hn; exact Finset.notMem_empty i ((Finset.mem_filter.mp h2).2 ▸ by simp [suppFam, hn])
          exact e1.trans e2.symm
        · intro S _; refine ⟨(S, Q0), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, suppFam, Q0, ne_eq, not_true_eq_false, Finset.filter_false]
        · intro ⟨S, P'⟩ h; dsimp only
          have hs := (Finset.mem_filter.mp h).2
          rw [hfhat S P', hs]; simp
      · apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => (p.1, p.2 i)) ?_ ?_ ?_ ?_
        · intro ⟨S, P'⟩ h
          have hs := (Finset.mem_filter.mp h).2
          have hi : i ∈ suppFam P' := by rw [hs]; simp
          exact Finset.mem_product.mpr ⟨Finset.mem_univ S, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩⟩
        · intro ⟨S1, P1⟩ h1 ⟨S2, P2⟩ h2 heq
          have hS : S1 = S2 := congrArg Prod.fst heq
          have hPi : P1 i = P2 i := congrArg Prod.snd heq
          subst hS; refine Prod.ext rfl (funext fun j => ?_)
          by_cases hj : j = i
          · subst hj; exact hPi
          · have e1 : P1 j = ∅ := by by_contra hn; exact hj (Finset.mem_singleton.mp ((Finset.mem_filter.mp h1).2 ▸ by simp [suppFam, hn]))
            have e2 : P2 j = ∅ := by by_contra hn; exact hj (Finset.mem_singleton.mp ((Finset.mem_filter.mp h2).2 ▸ by simp [suppFam, hn]))
            exact e1.trans e2.symm
        · intro ⟨S, T⟩ hST
          have hTne : T ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_product.mp hST).2).1
          let Q1 : (j : Fin 9) → Finset (β j) := fun j => if he : j = i then he ▸ T else ∅
          refine ⟨(S, Q1), ?_, by simp [Q1]⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
          ext j; by_cases hj : j = i
          · subst hj; simp [suppFam, Q1, hTne]
          · simp [suppFam, Q1, hj]
        · intro ⟨S, P'⟩ h; dsimp only
          have hs := (Finset.mem_filter.mp h).2
          rw [hfhat S P', hs]
          simp [Finset.singleton_ne_empty, Finset.singleton_inj]; rfl
    · intro A _ hns
      apply Finset.sum_eq_zero; intro ⟨S, P'⟩ h
      have hs : suppFam P' = A := (Finset.mem_filter.mp h).2
      have h0 : A ≠ ∅ := fun he => hns (by simp [he])
      have h1 : ∀ i : Fin 9, A ≠ {i} := fun i he => hns (by simp [sing, he])
      rw [hfhat S P', hs]; simp [h0, h1, entTerm_zero']
  have hedge_sum : ∀ i : Fin 9,
      ∑ S : Finset (Fin 9), ∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
        entTerm (fhatB x (indEdgeR i) (S.erase i) *
          fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (decide (i ∈ S), T))) =
      edgeQ x i * (entB (bi i) (B i) - entH (z i ^ 2) - entH (v i * a i ^ 2) +
        (1 - z i ^ 2 - v i * a i ^ 2) * edgeEstar x i) := by
    intro i
    have hsplitS : ∀ F : Bool → Finset (Fin 9) → ℝ,
        ∑ S : Finset (Fin 9), F (decide (i ∈ S)) (S.erase i) =
        ∑ b : Bool, ∑ S' ∈ (Finset.univ.erase i).powerset, F b S' := by
      intro F
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun S _ => (decide (i ∈ S), S.erase i)) ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ S))⟩
      · intro S1 _ S2 _ h
        have hb : (i ∈ S1) ↔ (i ∈ S2) := by
          have := congrArg Prod.fst h; simpa using this
        have he : S1.erase i = S2.erase i := congrArg Prod.snd h
        ext j; by_cases hj : j = i
        · subst hj; exact hb
        · have := Finset.ext_iff.mp he j; simpa [hj] using this
      · intro ⟨b, S'⟩ h
        have hni : i ∉ S' := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_product.mp h).2 hi)).1 rfl
        refine ⟨if b then insert i S' else S', Finset.mem_univ _, ?_⟩
        cases b <;> simp [hni, Finset.erase_eq_of_notMem]
      · intro _ _; rfl
    rw [hsplitS (fun b S' => ∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
      entTerm (fhatB x (indEdgeR i) S' * fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T))))]
    have hQsq : ∑ S' ∈ (Finset.univ.erase i).powerset, (fhatB x (indEdgeR i) S') ^ 2 = edgeQ x i := by
      rw [← sum_sq_fhatB_indEdge hx i]; symm; symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hns
      have hi : i ∈ S := Classical.byContradiction fun hni =>
        hns (Finset.mem_powerset.mpr fun j hj => Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hj), Finset.mem_univ j⟩)
      simp [fhatB_indEdge hx i S, hi]
    have hQent : ∑ S' ∈ (Finset.univ.erase i).powerset, entTerm (fhatB x (indEdgeR i) S') =
        edgeQ x i * edgeEstar x i := by
      rw [← sum_entH_fhatB_indEdge hx i]
      simp_rw [entTerm_eq_entH]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hns
      have hi : i ∈ S := Classical.byContradiction fun hni =>
        hns (Finset.mem_powerset.mpr fun j hj => Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hj), Finset.mem_univ j⟩)
      simp [fhatB_indEdge hx i S, hi, entH_zero]
    have hinner : ∀ b : Bool,
        ∑ S' ∈ (Finset.univ.erase i).powerset, ∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
          entTerm (fhatB x (indEdgeR i) S' * fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T))) =
        edgeQ x i * (∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
            entTerm (fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T)))) +
        (edgeQ x i * edgeEstar x i) * (∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
            (fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T))) ^ 2) := by
      intro b; rw [Finset.sum_comm]
      have hpt : ∀ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅,
          ∑ S' ∈ (Finset.univ.erase i).powerset,
            entTerm (fhatB x (indEdgeR i) S' * fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T))) =
          edgeQ x i * entTerm (fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T))) +
          (edgeQ x i * edgeEstar x i) * (fhatBoolB (bi i) (B i) (optFinsetEquiv.symm (b, T))) ^ 2 := by
        intro T _
        simp_rw [entTerm_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hQsq, ← Finset.mul_sum, hQent]
        ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hT0 : optFinsetEquiv.symm (false, (∅ : Finset (β i))) = ∅ := by ext o; cases o <;> simp [optFinsetEquiv]
    have hT1 : optFinsetEquiv.symm (true, (∅ : Finset (β i))) = {none} := by ext o; cases o <;> simp [optFinsetEquiv]
    have hc0 : fhatBoolB (bi i) (B i) ∅ = z i := fhatB_empty _ _
    have hc1 : fhatBoolB (bi i) (B i) {none} = Real.sqrt (v i) * a i := fhatBoolB_singleton (hbi i) (B i) none
    have hc1sq : (fhatBoolB (bi i) (B i) {none}) ^ 2 = v i * a i ^ 2 := by
      rw [hc1, mul_pow, validBias_sqrt_sq hx i]
    have hsum_opt : ∀ g : Finset (Option (β i)) → ℝ,
        ∑ b : Bool, ∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅, g (optFinsetEquiv.symm (b, T)) =
        (∑ U : Finset (Option (β i)), g U) - g ∅ - g {none} := by
      intro g
      have htot : ∑ U : Finset (Option (β i)), g U =
          ∑ b : Bool, ∑ T : Finset (β i), g (optFinsetEquiv.symm (b, T)) := by
        rw [← Equiv.sum_comp optFinsetEquiv.symm, Fintype.sum_prod_type]
      have hsp : ∀ b : Bool, ∑ T : Finset (β i), g (optFinsetEquiv.symm (b, T)) =
          g (optFinsetEquiv.symm (b, ∅)) +
          ∑ T ∈ (Finset.univ : Finset (Finset (β i))).erase ∅, g (optFinsetEquiv.symm (b, T)) :=
        fun b => (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)).symm
      have hb1 : ∑ b : Bool, g (optFinsetEquiv.symm (b, ∅)) = g {none} + g ∅ := by
        rw [Fintype.sum_bool, hT1, hT0]
      rw [htot, Finset.sum_congr rfl (fun b _ => hsp b), Finset.sum_add_distrib, hb1]; ring
    have hsqB := hsum_opt (fun U => (fhatBoolB (bi i) (B i) U) ^ 2)
    have hentB := hsum_opt (fun U => entTerm (fhatBoolB (bi i) (B i) U))
    rw [parsevalBoolB (hbi i) (B i), hc0, hc1sq] at hsqB
    rw [show (∑ U : Finset (Option (β i)), entTerm (fhatBoolB (bi i) (B i) U)) = entB (bi i) (B i) from rfl,
        entTerm_eq_entH, entTerm_eq_entH, hc0, hc1sq] at hentB
    rw [hentB, hsqB]; ring
  refine ⟨hmean, hpiv_c, hpiv_p, ?_⟩
  have hcore_split : ∑ S : Finset (Fin 9), entTerm (fhatB x K S) =
      entH (M ^ 2) + ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB x K S) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), entTerm_eq_entH, fhatB_empty]
  have hpriv_eq : ∀ i : Fin 9,
      edgeQ x i * (entB (bi i) (B i) - entH (z i ^ 2) - entH (v i * a i ^ 2) +
        (1 - z i ^ 2 - v i * a i ^ 2) * edgeEstar x i) -
      C * (edgeQ x i * (infB (bi i) (B i) - v i * a i)) =
      edgeQ x i * privTerm C (z i) (a i) (psiB C (bi i) (B i)) (x i) (edgeEstar x i) := by
    intro i
    change _ = edgeQ x i * ((entB (bi i) (B i) - (entH (z i ^ 2) + entH (1 - z i ^ 2)) -
      C * (infB (bi i) (B i) - 1 + z i ^ 2)) + entH (1 - z i ^ 2) - entH (v i * a i ^ 2) -
      C * (1 - z i ^ 2 - v i * a i) + (1 - z i ^ 2 - v i * a i ^ 2) * edgeEstar x i)
    ring
  simp only [psiB, hsupp_split, hedge_sum, hinf, hmean, etaB, psiCore]
  rw [hcore_split]
  have hc_mul : C * (∑ i, v i * P i + ∑ i, edgeQ x i * (infB (bi i) (B i) - v i * a i) - 1 + M ^ 2) =
      C * (∑ i, v i * P i - 1 + M ^ 2) + (∑ i, C * (edgeQ x i * (infB (bi i) (B i) - v i * a i))) := by
    rw [← Finset.mul_sum]; ring
  rw [hc_mul]
  have hcomb : (∑ i : Fin 9, edgeQ x i * (entB (bi i) (B i) - entH (z i ^ 2) - entH (v i * a i ^ 2) +
        (1 - z i ^ 2 - v i * a i ^ 2) * edgeEstar x i)) -
      (∑ i : Fin 9, C * (edgeQ x i * (infB (bi i) (B i) - v i * a i))) =
      ∑ i : Fin 9, edgeQ x i * privTerm C (z i) (a i) (psiB C (bi i) (B i)) (x i) (edgeEstar x i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => hpriv_eq i)
  change entH (M ^ 2) + ∑ S ∈ Finset.univ.erase ∅, entTerm (fhatB x K S) + _ -
      (entH (M ^ 2) + entH (1 - M ^ 2)) - _ =
    ∑ S ∈ Finset.univ.erase ∅, entTerm (fhatB x K S) - entH (1 - M ^ 2) - C * (∑ i, v i * P i - 1 + M ^ 2) +
      ∑ i : Fin 9, edgeQ x i * privTerm C (z i) (a i) (psiB C (bi i) (B i)) (x i) (edgeEstar x i)
  linarith [hcomb]

end C71a

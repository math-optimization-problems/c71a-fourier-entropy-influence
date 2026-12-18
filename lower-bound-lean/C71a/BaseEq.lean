module

public import C71a.AG23Eq2

@[expose] public section

namespace C71a


lemma vb0 {α : Type*} : ValidBias (fun _ : α => (0 : ℝ)) := validBias_zero α

lemma validBias_opt_zero {β : Type*} {x : ℝ} (hx : |x| < 1) :
    ValidBias (Option.elim' x (fun _ : β => (0 : ℝ))) :=
  validBias_elim_opt hx vb0

lemma dualPerm_spec (x : Fin 9 → Bool) :
    coreL (fun i => !(x (dualPerm i))) = -coreL x ∧
    ∀ i : Fin 9, onEdge i (fun j => !(x (dualPerm j))) = onEdge (dualPerm i) x := by
  have hc := List.all_eq_true.mp dualCheck_ok (bitsToNat x) (List.mem_range.mpr (bitsToNat_lt x))
  rw [natToBits_bitsToNat] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1, fun i => by
    have hi := List.all_eq_true.mp hc.2 i (List.mem_finRange i)
    exact beq_iff_eq.mp hi⟩

lemma coreL_singleton_check :
    (List.finRange 9).all (fun i =>
      ((List.range 512).foldl (fun acc n =>
        let z := natToBits n
        acc + coreL z * (if z i then 1 else -1)) (0 : Int)) == 114) = true := by
  decide +kernel

lemma sum_coreL_walsh_singleton (i : Fin 9) :
    ∑ z : Fin 9 → Bool, (coreL z : ℝ) * boolSign (z i) = 114 := by
  have hfold : ∀ (k : Nat),
      (((List.range k).foldl (fun acc n =>
        let z := natToBits n
        acc + coreL z * (if z i then 1 else -1)) (0 : Int) : Int) : ℝ) =
      ∑ n ∈ Finset.range k, (coreL (natToBits n) : ℝ) * boolSign (natToBits n i) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
      simp only [Int.cast_add, Int.cast_mul, ih]
      congr 1; cases natToBits k i <;> simp [boolSign]
  have hck := beq_iff_eq.mp (List.all_eq_true.mp coreL_singleton_check i (List.mem_finRange i))
  have hcast : ∑ n ∈ Finset.range 512,
      (coreL (natToBits n) : ℝ) * boolSign (natToBits n i) = (114 : ℝ) := by
    rw [← hfold 512]; exact_mod_cast hck
  rw [← hcast]
  refine Finset.sum_bij (fun z _ => bitsToNat z) (fun z _ => Finset.mem_range.mpr (bitsToNat_lt z)) ?_ ?_ ?_
  · intro z1 _ z2 _ heq
    rw [← natToBits_bitsToNat z1, ← natToBits_bitsToNat z2, heq]
  · intro n hn
    have hlt : n < 512 := Finset.mem_range.mp hn
    have hbi : bitsToNat (natToBits n) = n := by
      have : (List.range 512).all (fun m => bitsToNat (natToBits m) == m) = true := by decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp this n (List.mem_range.mpr hlt))
    exact ⟨natToBits n, Finset.mem_univ _, hbi⟩
  · intro z _; rw [natToBits_bitsToNat]

lemma fhatB_zero_coreL_singleton (i : Fin 9) :
    fhatB (fun _ => 0) (fun z => (coreL z : ℝ)) {i} = 57 / 256 := by
  rw [fhatB_zero, fourierCoeffReal]
  simp only [walshCharOn_singleton, Fintype.card_fin, sum_coreL_walsh_singleton]
  norm_num

lemma fhatB_zero_coreL_empty :
    fhatB (fun _ => 0) (fun z => (coreL z : ℝ)) ∅ = 0 := by
  let pe : (Fin 9 → Bool) ≃ (Fin 9 → Bool) :=
    ⟨fun z i => !(z (dualPerm i)), fun z i => !(z (dualPerm.symm i)),
     fun z => by funext i; simp, fun z => by funext i; simp⟩
  rw [fhatB_zero, fourierCoeffReal]
  have hsum : ∑ z : Fin 9 → Bool, (coreL z : ℝ) = -∑ z : Fin 9 → Bool, (coreL z : ℝ) := by
    conv_lhs => rw [← Equiv.sum_comp pe]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro z _
    have h := (dualPerm_spec z).1
    change ((coreL (fun i => !(z (dualPerm i))) : ℤ) : ℝ) = _
    rw [h]; push_cast; rfl
  simp only [walshCharOn_empty, mul_one]
  have hs0 : ∑ z : Fin 9 → Bool, (coreL z : ℝ) = 0 := by linarith
  rw [hs0, mul_zero]

lemma expBoolB_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x : β → ℝ) (f : (α → Bool) → Bool) :
    expBoolB x (fun y => f (y ∘ e)) = expBoolB (x ∘ e) f := by
  unfold expBoolB; rw [← fhatB_empty, ← fhatB_empty]
  simpa using fhatB_transport e x (fun z => boolSign (f z)) ∅

lemma entB_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x : β → ℝ) (f : (α → Bool) → Bool) :
    entB x (fun y => f (y ∘ e)) = entB (x ∘ e) f := by
  unfold entB
  simp_rw [show ∀ S : Finset β, fhatBoolB x (fun y => f (y ∘ e)) S =
      fhatB (x ∘ e) (fun z => boolSign (f z)) (S.map e.symm.toEmbedding) from
    fun S => fhatB_transport e x (fun z => boolSign (f z)) S]
  exact Equiv.sum_comp (Equiv.finsetCongr e.symm) (fun S => entTerm (fhatB (x ∘ e) (fun z => boolSign (f z)) S))

lemma infB_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x : β → ℝ) (f : (α → Bool) → Bool) :
    infB x (fun y => f (y ∘ e)) = infB (x ∘ e) f := by
  unfold infB
  simp_rw [show ∀ S : Finset β, fhatBoolB x (fun y => f (y ∘ e)) S =
      fhatB (x ∘ e) (fun z => boolSign (f z)) (S.map e.symm.toEmbedding) from
    fun S => fhatB_transport e x (fun z => boolSign (f z)) S]
  have hcard : ∀ S : Finset β, (S.card : ℝ) = ((S.map e.symm.toEmbedding).card : ℝ) := by
    intro S; rw [Finset.card_map]
  simp_rw [hcard]
  exact Equiv.sum_comp (Equiv.finsetCongr e.symm)
    (fun S => (S.card : ℝ) * (fhatB (x ∘ e) (fun z => boolSign (f z)) S) ^ 2)

lemma psiB_transport (C : ℝ) {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x : β → ℝ) (f : (α → Bool) → Bool) :
    psiB C x (fun y => f (y ∘ e)) = psiB C (x ∘ e) f := by
  simp only [psiB, entB_transport, infB_transport, expBoolB_transport]

lemma pivB_transport {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {x : β → ℝ} (hx : ValidBias x) (f : (α → Bool) → Bool) (a : α) :
    pivB x (fun y => f (y ∘ e)) (e a) = pivB (x ∘ e) f a := by
  have hxe : ValidBias (x ∘ e) := fun i => hx (e i)
  have h1 := fhatBoolB_singleton hx (fun y => f (y ∘ e)) (e a)
  have h2 := fhatBoolB_singleton hxe f a
  have htr : fhatBoolB x (fun y => f (y ∘ e)) {e a} = fhatBoolB (x ∘ e) f {a} := by
    change fhatB x (fun y => boolSign (f (y ∘ e))) {e a} = fhatB (x ∘ e) (fun z => boolSign (f z)) {a}
    rw [fhatB_transport e x (fun z => boolSign (f z)) {e a}]; simp
  rw [htr, h2] at h1
  exact mul_left_cancel₀ (validBias_sqrt_pos hx (e a)).ne' h1.symm

lemma isMonotoneOn_transport {α β : Type*} (e : α ≃ β) {f : (α → Bool) → Bool} (hm : IsMonotoneOn f) :
    IsMonotoneOn (fun y : β → Bool => f (y ∘ e)) :=
  fun _ _ h => hm _ _ (fun a => h (e a))

lemma entB_infB_of_antisym {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α ≃ α) (x : α → ℝ) (f : (α → Bool) → Bool)
    (hx : ∀ i, x (σ i) = x i)
    (hf : ∀ z, f (fun i => !(z (σ i))) = !(f z)) :
    entB (fun i => -x i) f = entB x f ∧ infB (fun i => -x i) f = infB x f := by
  have hfeq : f = fun z => dualGate f (z ∘ σ) := by
    funext z; unfold dualGate; simp only [Function.comp_apply, hf, Bool.not_not]
  have hxe : (fun i => -x i) ∘ σ = fun i => -x i := by funext i; simp [hx i]
  have hdual := dualGate_spec 0 x f
  have hsq : ∀ S : Finset α, (fhatBoolB (fun i => -x i) (dualGate f) S) ^ 2 = (fhatBoolB x f S) ^ 2 := by
    intro S; rw [fhatBoolB_dualGate, neg_sq, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul]; norm_num
  have hde : entB (fun i => -x i) (dualGate f) = entB x f := by
    unfold entB; exact Finset.sum_congr rfl (fun S _ => by rw [entTerm_eq_entH, entTerm_eq_entH, hsq])
  have hdi : infB (fun i => -x i) (dualGate f) = infB x f := by
    unfold infB; exact Finset.sum_congr rfl (fun S _ => by rw [hsq])
  constructor
  · conv_lhs => rw [hfeq]; rw [entB_transport, hxe, hde]
  · conv_lhs => rw [hfeq]; rw [infB_transport, hxe, hdi]

def chainOpt {α β : Type*} (A : (Option α → Bool) → Bool) (B : (Option β → Bool) → Bool) :
    (Option (β ⊕ α) → Bool) → Bool :=
  fun u => A (Option.elim' (B (Option.elim' (u none) (fun b => u (some (Sum.inl b)))))
    (fun a => u (some (Sum.inr a))))

private def chainGam (α β : Type) : Option α → Type
  | none => Option β
  | some _ => Unit

private instance {α β : Type} [Fintype β] : (o : Option α) → Fintype (chainGam α β o)
  | none => inferInstanceAs (Fintype (Option β))
  | some _ => inferInstanceAs (Fintype Unit)

private instance {α β : Type} [DecidableEq β] : (o : Option α) → DecidableEq (chainGam α β o)
  | none => inferInstanceAs (DecidableEq (Option β))
  | some _ => inferInstanceAs (DecidableEq Unit)

lemma chainOpt_spec (C : ℝ) {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : (Option α → Bool) → Bool} {B : (Option β → Bool) → Bool}
    (hA : IsMonotoneOn A) (hB : IsMonotoneOn B)
    {xm : ℝ} {yb : β → ℝ} {ya : α → ℝ}
    (hxm : |xm| < 1) (hyb : ValidBias yb) (hya : ValidBias ya)
    (hzm : |expBoolB (Option.elim' xm yb) B| < 1) :
    let uB : Option β → ℝ := Option.elim' xm yb
    let zB : ℝ := expBoolB uB B
    let uA : Option α → ℝ := Option.elim' zB ya
    let u : Option (β ⊕ α) → ℝ := Option.elim' xm (Sum.elim yb ya)
    IsMonotoneOn (chainOpt A B) ∧
    expBoolB u (chainOpt A B) = expBoolB uA A ∧
    pivB u (chainOpt A B) none = pivB uA A none * pivB uB B none ∧
    (∀ b : β, pivB u (chainOpt A B) (some (Sum.inl b)) = pivB uA A none * pivB uB B (some b)) ∧
    (∀ a : α, pivB u (chainOpt A B) (some (Sum.inr a)) = pivB uA A (some a)) ∧
    psiB C u (chainOpt A B) = psiB C uA A + pivB uA A none * psiB C uB B := by
  intro uB zB uA u
  let γ : Option α → Type := chainGam α β
  let e : ((o : Option α) × γ o) ≃ Option (β ⊕ α) :=
    { toFun := fun
        | ⟨none, none⟩ => none
        | ⟨none, some b⟩ => some (Sum.inl b)
        | ⟨some a, ()⟩ => some (Sum.inr a)
      invFun := fun
        | none => ⟨none, none⟩
        | some (Sum.inl b) => ⟨none, some b⟩
        | some (Sum.inr a) => ⟨some a, ()⟩
      left_inv := fun
        | ⟨none, none⟩ => rfl
        | ⟨none, some _⟩ => rfl
        | ⟨some _, ()⟩ => rfl
      right_inv := fun
        | none => rfl
        | some (Sum.inl _) => rfl
        | some (Sum.inr _) => rfl }
  let G : (o : Option α) → (γ o → Bool) → Bool := fun
    | none => B
    | some _ => idGate
  have hG : ∀ o, IsMonotoneOn (G o) := fun o => by
    cases o
    · exact hB
    · exact (idGate_spec C 0 (by norm_num)).1
  have hu : ValidBias u := validBias_elim_opt hxm (fun s => by cases s with | inl b => exact hyb b | inr a => exact hya a)
  have hue : ValidBias (u ∘ e) := fun p => hu (e p)
  have hid_eq : ∀ a : α, (fun b : Unit => (u ∘ e) ⟨some a, b⟩) = fun _ => ya a := fun _ => funext fun () => rfl
  have hB_eq : (fun b : Option β => (u ∘ e) ⟨none, b⟩) = uB := by funext b; cases b <;> rfl
  have hx_eq : (fun o : Option α => expBoolB (fun b => (u ∘ e) ⟨o, b⟩) (G o)) = uA := by
    funext o; cases o with
    | none => exact (congrArg (fun f => expBoolB f B) hB_eq)
    | some a =>
      have : expBoolB (fun b : Unit => (u ∘ e) ⟨some a, b⟩) idGate = expBoolB (fun _ : Unit => ya a) idGate :=
        congrArg (fun f => expBoolB f idGate) (hid_eq a)
      exact this.trans (idGate_spec C (ya a) (hya a)).2.1
  have hx : ValidBias (fun o => expBoolB (fun b => (u ∘ e) ⟨o, b⟩) (G o)) := by
    rw [hx_eq]; exact validBias_elim_opt hzm hya
  have hfun : chainOpt A B = fun w => sigmaCompose A G (w ∘ e) := by
    funext w; unfold chainOpt sigmaCompose; congr 1; funext o; cases o with
    | none => exact congrArg B (funext fun b => by cases b <;> rfl)
    | some a => rfl
  obtain ⟨hm, hex, hpiv, hpsi⟩ := sigmaCompose_spec C hue hA hG hx
  rw [hx_eq] at hex hpiv hpsi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]; exact isMonotoneOn_transport e hm
  · rw [hfun, expBoolB_transport]; exact hex
  · rw [hfun, show (none : Option (β ⊕ α)) = e ⟨none, none⟩ from rfl, pivB_transport e hu]
    have h1 := hpiv none none
    exact h1.trans (congrArg (pivB uA A none * ·) (congrArg (fun f => pivB f B none) hB_eq))
  · intro b
    rw [hfun, show some (Sum.inl b) = e ⟨none, some b⟩ from rfl, pivB_transport e hu]
    have h1 := hpiv none (some b)
    exact h1.trans (congrArg (pivB uA A none * ·) (congrArg (fun f => pivB f B (some b)) hB_eq))
  · intro a
    rw [hfun, show some (Sum.inr a) = e ⟨some a, ()⟩ from rfl, pivB_transport e hu]
    have h1 := hpiv (some a) ()
    have h2 : pivB (fun b : Unit => (u ∘ e) ⟨some a, b⟩) idGate () = 1 :=
      (congrArg (fun f => pivB f idGate ()) (hid_eq a)).trans (idGate_spec C (ya a) (hya a)).2.2.1
    exact h1.trans ((congrArg (pivB uA A (some a) * ·) h2).trans (mul_one _))
  · rw [hfun, psiB_transport, hpsi, Fintype.sum_option]
    have hsum0 : ∑ a : α, pivB uA A (some a) * psiB C (fun b : Unit => (u ∘ e) ⟨some a, b⟩) idGate = 0 := by
      apply Finset.sum_eq_zero; intro a _
      have h2 : psiB C (fun b : Unit => (u ∘ e) ⟨some a, b⟩) idGate = 0 :=
        (congrArg (fun f => psiB C f idGate) (hid_eq a)).trans (idGate_spec C (ya a) (hya a)).2.2.2
      rw [h2, mul_zero]
    rw [show (∑ a : α, pivB uA A (some a) * psiB C (fun b => (u ∘ e) ⟨some a, b⟩) (G (some a))) = 0 from hsum0,
        add_zero]
    exact congrArg (psiB C uA A + pivB uA A none * ·) (congrArg (fun f => psiB C f B) hB_eq)

structure SelfDualMarked where
  β : Type
  [instF : Fintype β]
  [instD : DecidableEq β]
  B : (Option β → Bool) → Bool
  hmono : IsMonotoneOn B
  σ : β ≃ β
  hdual : ∀ y z, B (Option.elim' (!y) (fun b => !(z (σ b)))) = !(B (Option.elim' y z))

attribute [instance] SelfDualMarked.instF SelfDualMarked.instD

noncomputable def SelfDualMarked.m (R : SelfDualMarked) : ℝ :=
  pivB (fun _ : Option R.β => (0 : ℝ)) R.B none

noncomputable def SelfDualMarked.psi0 (C : ℝ) (R : SelfDualMarked) : ℝ :=
  psiB C (fun _ : Option R.β => (0 : ℝ)) R.B

lemma SelfDualMarked.opt_eq_zero (R : SelfDualMarked) :
    Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ)) = fun _ => 0 := by
  funext o; cases o <;> rfl

lemma SelfDualMarked.m_nonneg (R : SelfDualMarked) : 0 ≤ R.m :=
  pivB_nonneg vb0 R.hmono none

lemma SelfDualMarked.halfSum_antisym (R : SelfDualMarked) (z : R.β → Bool) :
    halfSum R.B (fun b => !(z (R.σ b))) = -halfSum R.B z := by
  unfold halfSum
  have h1 := R.hdual false z
  have h2 := R.hdual true z
  simp only [Bool.not_false, Bool.not_true] at h1 h2
  rw [h1, h2, boolSign_not, boolSign_not]; ring

lemma SelfDualMarked.A_empty_zero (R : SelfDualMarked) :
    fhatB (fun _ : R.β => (0 : ℝ)) (halfSum R.B) ∅ = 0 := by
  let pe : (R.β → Bool) ≃ (R.β → Bool) :=
    ⟨fun z b => !(z (R.σ b)), fun z b => !(z (R.σ.symm b)),
     fun z => by funext b; simp, fun z => by funext b; simp⟩
  have hsum : expB (fun _ : R.β => (0 : ℝ)) (halfSum R.B) =
      -expB (fun _ : R.β => (0 : ℝ)) (halfSum R.B) := by
    unfold expB; conv_lhs => rw [← Equiv.sum_comp pe]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro z _
    have hmu : muB (fun _ : R.β => (0 : ℝ)) (pe z) = muB (fun _ => 0) z := by
      simp [muB_zero]
    change muB (fun _ => 0) (pe z) * halfSum R.B (fun b => !(z (R.σ b))) = _
    rw [hmu, R.halfSum_antisym]; ring
  rw [fhatB_empty]; linarith

lemma SelfDualMarked.D_empty (R : SelfDualMarked) :
    fhatB (fun _ : R.β => (0 : ℝ)) (halfDiffOpt R.B) ∅ = R.m := by
  have h := (opt_mean_piv (y := fun _ : R.β => (0 : ℝ)) (by norm_num : |(0 : ℝ)| < 1) vb0 R.B).1
  rw [R.opt_eq_zero] at h; exact h.symm

lemma SelfDualMarked.mean_piv_at (R : SelfDualMarked) {x : ℝ} (hx : |x| < 1) :
    pivB (Option.elim' x (fun _ : R.β => (0 : ℝ))) R.B none = R.m ∧
    expBoolB (Option.elim' x (fun _ : R.β => (0 : ℝ))) R.B = R.m * x := by
  have h := opt_mean_piv hx vb0 R.B
  rw [R.A_empty_zero, R.D_empty, zero_add, mul_comm x R.m] at h
  exact h

theorem SelfDualMarked.eq4_bound (C : ℝ) (R : SelfDualMarked) {x eStar : ℝ}
    (hm1 : R.m < 1) (hm_lo : (24 : ℝ) / 10000 ≤ R.m) (hx : |x| ≤ (1 : ℝ) / 1000)
    (hpen : R.m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) ≤ (1 : ℝ) / 30) :
    let u := Option.elim' x (fun _ : R.β => (0 : ℝ))
    R.psi0 C - C * (1 - R.m) - entTerm R.m - x ^ 2 / 30 + (1 - R.m ^ 2) * eStar ≤
      privTerm C (R.m * x) R.m (psiB C u R.B) x eStar := by
  intro u
  have hx1 : |x| < 1 := lt_of_le_of_lt hx (by norm_num)
  have hm0 : 0 < R.m := lt_of_lt_of_le (by norm_num) hm_lo
  set y0 : R.β → ℝ := fun _ => 0
  set A : Finset R.β → ℝ := fun T => fhatB y0 (halfSum R.B) T
  set D : Finset R.β → ℝ := fun T => fhatB y0 (halfDiffOpt R.B) T
  have hD_bool : ∀ z : R.β → Bool, halfDiffOpt R.B z = 0 ∨ halfDiffOpt R.B z = 1 := by
    intro z; unfold halfDiffOpt
    have hle : R.B (Option.elim' false z) ≤ R.B (Option.elim' true z) :=
      R.hmono _ _ (fun o => by cases o <;> simp)
    cases h1 : R.B (Option.elim' false z) <;> cases h2 : R.B (Option.elim' true z) <;>
      simp_all [boolSign]
    · exact absurd hle (by decide)
  have hD_sq : ∑ T : Finset R.β, (D T) ^ 2 = R.m := by
    simp_rw [D, sq]; rw [plancherelB vb0]
    rw [show expB y0 (fun z => halfDiffOpt R.B z * halfDiffOpt R.B z) = expB y0 (halfDiffOpt R.B) by
      congr 1; funext z; rcases hD_bool z with h | h <;> simp [h], ← fhatB_empty]
    exact R.D_empty
  have hA_sq : ∑ T : Finset R.β, (A T) ^ 2 = 1 - R.m := by
    simp_rw [A, sq]; rw [plancherelB vb0]
    have hpt : ∀ z : R.β → Bool, halfSum R.B z * halfSum R.B z = 1 - halfDiffOpt R.B z := by
      intro z; unfold halfSum halfDiffOpt
      have hle : R.B (Option.elim' false z) ≤ R.B (Option.elim' true z) :=
        R.hmono _ _ (fun o => by cases o <;> simp)
      cases h1 : R.B (Option.elim' false z) <;> cases h2 : R.B (Option.elim' true z) <;>
        simp_all [boolSign]
      · exact absurd hle (by decide)
    simp_rw [hpt, expB_sub, expB_const, ← fhatB_empty]; rw [R.D_empty]
  have hNE_D : ∑ T ∈ (Finset.univ : Finset (Finset R.β)).erase ∅, (D T) ^ 2 = R.m - R.m ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun T => (D T) ^ 2) (Finset.mem_univ ∅)
    rw [hD_sq, show D ∅ = R.m from R.D_empty] at h; linarith
  have hNE_A : ∑ T ∈ (Finset.univ : Finset (Finset R.β)).erase ∅, (A T) ^ 2 = 1 - R.m := by
    have h := Finset.add_sum_erase Finset.univ (fun T => (A T) ^ 2) (Finset.mem_univ ∅)
    rw [hA_sq, show A ∅ = 0 from R.A_empty_zero] at h; linarith
  let σo : Option R.β ≃ Option R.β := Equiv.optionCongr R.σ
  have heven := entB_infB_of_antisym σo u R.B
    (fun o => by cases o <;> rfl)
    (fun w => by
      have hw : w = Option.elim' (w none) (w ∘ some) := by funext o; cases o <;> rfl
      have h1 : (fun o => !(w (σo o))) = Option.elim' (!(w none)) (fun b => !((w ∘ some) (R.σ b))) := by
        funext o; cases o <;> rfl
      rw [h1, R.hdual, ← hw])
  have huneg : (fun o => -u o) = Option.elim' (-x) y0 := by funext o; cases o <;> simp [u, y0]
  rw [huneg] at heven
  have hinf_of : ∀ t : ℝ, |t| < 1 →
      infB (Option.elim' t y0) R.B =
        (1 - t ^ 2) * R.m + ∑ T : Finset R.β, (T.card : ℝ) * ((A T) ^ 2 + (D T) ^ 2) +
        2 * t * ∑ T : Finset R.β, (T.card : ℝ) * (A T * D T) := by
    intro t ht
    have hv : 0 < 1 - t ^ 2 := by have := abs_lt.mp ht; nlinarith
    have hsqt : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hv.le
    unfold infB; rw [← Equiv.sum_comp optFinsetEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcard_f : ∀ T : Finset R.β, (optFinsetEquiv.symm (false, T)).card = T.card := by
      intro T; simp [optFinsetEquiv, Finset.card_image_of_injective _ (Option.some_injective _)]
    have hcard_t : ∀ T : Finset R.β, (optFinsetEquiv.symm (true, T)).card = T.card + 1 := by
      intro T; simp [optFinsetEquiv, Finset.card_image_of_injective _ (Option.some_injective _)]
    have hsp_f : ∀ T, fhatBoolB (Option.elim' t y0) R.B (optFinsetEquiv.symm (false, T)) = A T + t * D T :=
      fun T => by simpa [A, D] using fhatB_opt_split ht R.B false T
    have hsp_t : ∀ T, fhatBoolB (Option.elim' t y0) R.B (optFinsetEquiv.symm (true, T)) = Real.sqrt (1 - t ^ 2) * D T :=
      fun T => by simpa [D] using fhatB_opt_split ht R.B true T
    simp only [hsp_f, hsp_t, hcard_f, hcard_t]
    rw [← hD_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro T _
    push_cast; rw [mul_pow, hsqt]; ring
  have hinf_eq : infB u R.B = (1 - x ^ 2) * R.m + (infB (fun _ => 0) R.B - R.m) := by
    have h1 := hinf_of x hx1
    have h2 := hinf_of (-x) (by rwa [abs_neg])
    have h0 := hinf_of 0 (by norm_num)
    rw [R.opt_eq_zero] at h0
    have he := heven.2
    change infB (Option.elim' (-x) y0) R.B = infB (Option.elim' x y0) R.B at he
    change infB (Option.elim' x y0) R.B = _
    linarith [show (-x) ^ 2 = x ^ 2 by ring]
  have hent_of : ∀ t : ℝ, |t| < 1 →
      entB (Option.elim' t y0) R.B =
        entH ((R.m * t) ^ 2) + entH ((1 - t ^ 2) * R.m ^ 2) +
        ∑ T ∈ (Finset.univ : Finset (Finset R.β)).erase ∅,
          (entTerm (A T + t * D T) + entTerm (Real.sqrt (1 - t ^ 2) * D T)) := by
    intro t ht
    have hv : 0 < 1 - t ^ 2 := by have := abs_lt.mp ht; nlinarith
    have hsqt : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hv.le
    unfold entB; rw [← Equiv.sum_comp optFinsetEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsp_f : ∀ T, fhatBoolB (Option.elim' t y0) R.B (optFinsetEquiv.symm (false, T)) = A T + t * D T :=
      fun T => by simpa [A, D] using fhatB_opt_split ht R.B false T
    have hsp_t : ∀ T, fhatBoolB (Option.elim' t y0) R.B (optFinsetEquiv.symm (true, T)) = Real.sqrt (1 - t ^ 2) * D T :=
      fun T => by simpa [D] using fhatB_opt_split ht R.B true T
    simp only [hsp_f, hsp_t]
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    have hA0 : A ∅ = 0 := R.A_empty_zero
    have hD0 : D ∅ = R.m := R.D_empty
    rw [entTerm_eq_entH, entTerm_eq_entH, mul_pow, hsqt, hA0, hD0]
    congr 1; · rw [zero_add, mul_comm t R.m]; ring
    · exact Finset.sum_congr rfl (fun T _ => add_comm _ _)
  have he_p := hent_of x hx1
  have he_m := hent_of (-x) (by rwa [abs_neg])
  have he_0 := hent_of 0 (by norm_num)
  rw [R.opt_eq_zero] at he_0
  have hloss := eq4_sum_loss ((Finset.univ : Finset (Finset R.β)).erase ∅) A D hm0 hm1 hm_lo hx
    (le_of_eq hNE_A) hNE_D
  have hloss' : -(2 * x ^ 2 * ((1 : ℝ) / 30)) ≤
      ∑ T ∈ (Finset.univ : Finset (Finset R.β)).erase ∅,
        (entTerm (A T + x * D T) + entTerm (A T - x * D T) +
          2 * entTerm (Real.sqrt (1 - x ^ 2) * D T) - 2 * entTerm (A T) - 2 * entTerm (D T)) :=
    (show -(2 * x ^ 2 * ((1 : ℝ) / 30)) ≤
      -(2 * x ^ 2 * (R.m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)))) by
      nlinarith [sq_nonneg x]).trans hloss
  have hsum_id : ∑ T ∈ (Finset.univ : Finset (Finset R.β)).erase ∅,
        (entTerm (A T + x * D T) + entTerm (A T - x * D T) +
          2 * entTerm (Real.sqrt (1 - x ^ 2) * D T) - 2 * entTerm (A T) - 2 * entTerm (D T)) =
      (∑ T ∈ Finset.univ.erase ∅, (entTerm (A T + x * D T) + entTerm (Real.sqrt (1 - x ^ 2) * D T))) +
      (∑ T ∈ Finset.univ.erase ∅, (entTerm (A T + -x * D T) + entTerm (Real.sqrt (1 - (-x) ^ 2) * D T))) -
      2 * (∑ T ∈ Finset.univ.erase ∅, (entTerm (A T + 0 * D T) + entTerm (Real.sqrt (1 - 0 ^ 2) * D T))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro T _
    rw [show A T + -x * D T = A T - x * D T by ring, show 1 - (-x) ^ 2 = 1 - x ^ 2 by ring,
        show A T + 0 * D T = A T by ring, show Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 by norm_num, one_mul]
    ring
  rw [hsum_id] at hloss'
  have hmp := (R.mean_piv_at hx1).2
  have hm0_mean := (R.mean_piv_at (by norm_num : |(0 : ℝ)| < 1)).2
  rw [R.opt_eq_zero, mul_zero] at hm0_mean
  have he_eq : entB (Option.elim' (-x) y0) R.B = entB u R.B := heven.1
  have hz_eq : entH ((R.m * 0) ^ 2) = 0 := by simp [entH_zero]
  have h1_eq : entH ((1 - (0 : ℝ) ^ 2) * R.m ^ 2) = entTerm R.m := by rw [entTerm_eq_entH]; simp
  have hneg_sq : (R.m * -x) ^ 2 = (R.m * x) ^ 2 := by ring
  have hneg_v : 1 - (-x) ^ 2 = 1 - x ^ 2 := by ring
  change entB u R.B = _ at he_p
  rw [hneg_sq, hneg_v, he_eq] at he_m
  rw [hz_eq, h1_eq] at he_0
  rw [show privTerm C (R.m * x) R.m (psiB C u R.B) x eStar =
      psiB C u R.B + entH (1 - (R.m * x) ^ 2) - entH ((1 - x ^ 2) * R.m ^ 2) -
      C * (1 - (R.m * x) ^ 2 - (1 - x ^ 2) * R.m) +
      (1 - (R.m * x) ^ 2 - (1 - x ^ 2) * R.m ^ 2) * eStar from rfl]
  unfold SelfDualMarked.psi0 psiB
  rw [hmp, hm0_mean, etaB_zero, etaB, hinf_eq]
  rw [hneg_v] at hloss'
  have h2e := congrArg₂ (· + ·) he_p he_m
  have hEnt : 0 ≤ (entB u R.B + entB u R.B) - 2 * entB (fun _ => 0) R.B -
      2 * entH ((R.m * x) ^ 2) - 2 * entH ((1 - x ^ 2) * R.m ^ 2) +
      2 * entTerm R.m + 2 * (x ^ 2 / 30) := by
    rw [h2e, he_0]
    exact (sub_nonneg.mpr hloss').trans_eq (by ring)
  apply le_of_sub_nonneg
  have hpos : 0 ≤ 2 * ((entB u R.B - (entH ((R.m * x) ^ 2) + entH (1 - (R.m * x) ^ 2)) -
      C * ((1 - x ^ 2) * R.m + (infB (fun _ => 0) R.B - R.m) - 1 + (R.m * x) ^ 2) +
      entH (1 - (R.m * x) ^ 2) - entH ((1 - x ^ 2) * R.m ^ 2) -
      C * (1 - (R.m * x) ^ 2 - (1 - x ^ 2) * R.m) +
      (1 - (R.m * x) ^ 2 - (1 - x ^ 2) * R.m ^ 2) * eStar) -
    (entB (fun _ => 0) R.B - 0 - C * (infB (fun _ => 0) R.B - 1 + 0 ^ 2) -
      C * (1 - R.m) - entTerm R.m - x ^ 2 / 30 + (1 - R.m ^ 2) * eStar)) :=
    hEnt.trans_eq (by ring)
  linarith only [hpos]

def SelfDualMarked.r0 : SelfDualMarked where
  β := Unit
  B := fun u => u (some ())
  hmono := fun _ _ h => h (some ())
  σ := Equiv.refl Unit
  hdual := fun _ _ => rfl

lemma SelfDualMarked.r0_spec (C : ℝ) :
    SelfDualMarked.r0.m = 0 ∧ SelfDualMarked.r0.psi0 C = 0 := by
  constructor
  · unfold SelfDualMarked.m SelfDualMarked.r0 pivB halfDiff
    simp [Function.update_of_ne, expB_const]
  · unfold SelfDualMarked.psi0 SelfDualMarked.r0
    have h1 : ∀ u : Option Unit → Bool, u (some ()) =
        sigmaCompose idGate (fun _ => fun u : Option Unit → Bool => u (some ())) (fun p => u p.2) := fun _ => rfl
    have hent : entB (fun _ : Option Unit => (0 : ℝ)) (fun u => u (some ())) = 0 := by
      have h : ∀ S : Finset (Option Unit),
          fhatBoolB (fun _ : Option Unit => (0 : ℝ)) (fun u => u (some ())) S =
          if S = {some ()} then 1 else 0 := by
        intro S
        have hch : (fun u : Option Unit → Bool => boolSign (u (some ()))) =
            chiB (fun _ : Option Unit => (0 : ℝ)) {some ()} := by
          funext u; simp [chiB, bitChi]
        unfold fhatBoolB fhatB; rw [hch, chiB_orthonormal vb0]; simp [eq_comm]
      unfold entB; simp_rw [h]
      rw [Finset.sum_eq_single ({some ()} : Finset (Option Unit))]
      · simp [entTerm]
      · intro b _ hb; simp [hb, entTerm]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hinf : infB (fun _ : Option Unit => (0 : ℝ)) (fun u => u (some ())) = 1 := by
      rw [infB_eq_sum_var_pivB vb0 (fun _ _ h => h (some ())), Fintype.sum_option, Fintype.sum_unique]
      have hpn : pivB (fun _ : Option Unit => (0 : ℝ)) (fun u => u (some ())) none = 0 := by
        have h : ∀ z : Option Unit → Bool, halfDiff (fun u => boolSign (u (some ()))) none z = 0 := fun z => by
          simp [halfDiff]
        exact (congrArg (expB (fun _ : Option Unit => (0 : ℝ))) (funext h)).trans (expB_const _ 0)
      have hps : pivB (fun _ : Option Unit => (0 : ℝ)) (fun u => u (some ())) (some ()) = 1 := by
        have h : ∀ z : Option Unit → Bool, halfDiff (fun u => boolSign (u (some ()))) (some ()) z = 1 := fun z => by
          simp only [halfDiff, Function.update_self, boolSign, Bool.false_eq_true, ↓reduceIte]; norm_num
        exact (congrArg (expB (fun _ : Option Unit => (0 : ℝ))) (funext h)).trans (expB_const _ 1)
      change (1 - 0 ^ 2) * pivB _ _ none + (1 - 0 ^ 2) * pivB _ _ (some ()) = 1
      rw [hpn, hps]; norm_num
    have hex : expBoolB (fun _ : Option Unit => (0 : ℝ)) (fun u => u (some ())) = 0 := by
      exact expBoolB_eq_zero_of_antisym (Equiv.refl _) _ _ (fun _ => by ring) (fun _ => rfl)
    simp only [psiB, hent, hinf, hex, etaB_zero]; ring

def SelfDualMarked.chain (A B : SelfDualMarked) : SelfDualMarked where
  β := B.β ⊕ A.β
  B := chainOpt A.B B.B
  hmono := (chainOpt_spec 0 A.hmono B.hmono (xm := 0) (yb := fun _ => 0) (ya := fun _ => 0)
    (by norm_num) vb0 vb0 (by
      rw [(B.mean_piv_at (by norm_num)).2, mul_zero]; norm_num)).1
  σ := Equiv.sumCongr B.σ A.σ
  hdual := fun y z => by
    unfold chainOpt
    simp only [Option.elim'_none, Option.elim'_some, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    rw [B.hdual y (fun b => z (Sum.inl b)), A.hdual _ (fun a => z (Sum.inr a))]

lemma SelfDualMarked.chain_spec (C : ℝ) (A B : SelfDualMarked) :
    (A.chain B).m = A.m * B.m ∧ (A.chain B).psi0 C = A.psi0 C + A.m * B.psi0 C := by
  have hz : expBoolB (Option.elim' (0 : ℝ) (fun _ : B.β => (0 : ℝ))) B.B = 0 := by
    rw [(B.mean_piv_at (by norm_num)).2, mul_zero]
  have hs := chainOpt_spec C A.hmono B.hmono (xm := 0) (yb := fun _ => 0) (ya := fun _ => 0)
    (by norm_num) vb0 vb0 (by rw [hz]; norm_num)
  have hu0 : Option.elim' (0 : ℝ) (Sum.elim (fun _ : B.β => (0 : ℝ)) (fun _ : A.β => (0 : ℝ))) = fun _ => 0 := by
    funext o; cases o with | none => rfl | some s => cases s <;> rfl
  have h1 := hs.2.2.1; have h2 := hs.2.2.2.2.2
  rw [hz, hu0, A.opt_eq_zero, B.opt_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

def agOptEquiv (β : Type) : (Fin 9 ⊕ (_ : Fin 9) × β) ≃ Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × β) where
  toFun
    | Sum.inl i => if h : i = 0 then none else some (Sum.inl ⟨i, h⟩)
    | Sum.inr ⟨i, b⟩ => some (Sum.inr (i, b))
  invFun
    | none => Sum.inl 0
    | some (Sum.inl ⟨i, _⟩) => Sum.inl i
    | some (Sum.inr (i, b)) => Sum.inr ⟨i, b⟩
  left_inv
    | Sum.inl i => by by_cases h : i = 0 <;> simp [h]
    | Sum.inr ⟨_, _⟩ => rfl
  right_inv
    | none => by simp
    | some (Sum.inl ⟨_, h⟩) => by simp [h]
    | some (Sum.inr (_, _)) => rfl

def dualPermNZ : {i : Fin 9 // i ≠ 0} ≃ {i : Fin 9 // i ≠ 0} where
  toFun i := ⟨dualPerm i.1, fun h => i.2 (dualPerm.injective (h.trans dualPerm_zero.symm))⟩
  invFun i := ⟨dualPerm.symm i.1, fun h => i.2 (by
    have := congrArg dualPerm h; rwa [Equiv.apply_symm_apply, dualPerm_zero] at this)⟩
  left_inv i := Subtype.ext (dualPerm.symm_apply_apply i.1)
  right_inv i := Subtype.ext (dualPerm.apply_symm_apply i.1)

lemma boolSign_inj {a b : Bool} (h : boolSign a = boolSign b) : a = b := by
  cases a <;> cases b <;> simp [boolSign] at h <;> norm_num at h <;> rfl

def SelfDualMarked.agWrap (R : SelfDualMarked) : SelfDualMarked where
  β := {i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β
  B := fun u => agInject (fun _ => R.B) (u ∘ agOptEquiv R.β)
  hmono := isMonotoneOn_transport (agOptEquiv R.β) (agInject_mono (fun _ => R.hmono))
  σ := Equiv.sumCongr dualPermNZ (Equiv.prodCongr dualPerm R.σ)
  hdual := fun y z => by
    apply boolSign_inj
    rw [boolSign_not]
    let w : Fin 9 ⊕ (i : Fin 9) × R.β → Bool := Option.elim' y z ∘ agOptEquiv R.β
    let w' : Fin 9 ⊕ (i : Fin 9) × R.β → Bool :=
      Option.elim' (!y) (fun b => !(z (Equiv.sumCongr dualPermNZ (Equiv.prodCongr dualPerm R.σ) b))) ∘ agOptEquiv R.β
    change boolSign (agInject (fun _ => R.B) w') = -boolSign (agInject (fun _ => R.B) w)
    rw [boolSign_agInject, boolSign_agInject]
    have hx : (fun i => w' (Sum.inl i)) = fun i => !(w (Sum.inl (dualPerm i))) := by
      funext i; by_cases h : i = 0
      · subst h; simp [w, w', agOptEquiv, dualPerm_zero]
      · have hd : dualPerm i ≠ 0 := fun h0 => h (dualPerm.injective (h0.trans dualPerm_zero.symm))
        simp [w, w', agOptEquiv, h, hd, dualPermNZ]
    have hdp := dualPerm_spec (fun i => w (Sum.inl i))
    have hsum : ∀ i : Fin 9, (if onEdge i (fun j => w' (Sum.inl j)) = true then (1 : ℝ) else 0) *
          boolSign (R.B (fun | none => w' (Sum.inl i) | some b => w' (Sum.inr ⟨i, b⟩))) =
        -((if onEdge (dualPerm i) (fun j => w (Sum.inl j)) = true then (1 : ℝ) else 0) *
          boolSign (R.B (fun | none => w (Sum.inl (dualPerm i)) | some b => w (Sum.inr ⟨dualPerm i, b⟩)))) := by
      intro i
      rw [show onEdge i (fun j => w' (Sum.inl j)) = onEdge (dualPerm i) (fun j => w (Sum.inl j)) by rw [hx, hdp.2 i]]
      have hb : (fun | none => w' (Sum.inl i) | some b => w' (Sum.inr ⟨i, b⟩)) =
          Option.elim' (!(w (Sum.inl (dualPerm i)))) (fun b => !((fun c => z (Sum.inr (dualPerm i, c))) (R.σ b))) := by
        funext o; cases o
        · exact congrFun hx i
        · rfl
      have hb2 : (fun | none => w (Sum.inl (dualPerm i)) | some b => w (Sum.inr ⟨dualPerm i, b⟩)) =
          Option.elim' (w (Sum.inl (dualPerm i))) (fun b => z (Sum.inr (dualPerm i, b))) := by
        funext o; cases o <;> rfl
      rw [hb, hb2, R.hdual (w (Sum.inl (dualPerm i))) (fun c => z (Sum.inr (dualPerm i, c))), boolSign_not]; ring
    have hsum_eq : ∑ i : Fin 9, (if onEdge i (fun j => w' (Sum.inl j)) = true then (1 : ℝ) else 0) *
          boolSign (R.B (fun | none => w' (Sum.inl i) | some b => w' (Sum.inr ⟨i, b⟩))) =
        -∑ i : Fin 9, (if onEdge i (fun j => w (Sum.inl j)) = true then (1 : ℝ) else 0) *
          boolSign (R.B (fun | none => w (Sum.inl i) | some b => w (Sum.inr ⟨i, b⟩))) := by
      rw [Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Equiv.sum_comp dualPerm (fun i =>
        (if onEdge i (fun j => w (Sum.inl j)) = true then (1 : ℝ) else 0) *
          boolSign (R.B (fun | none => w (Sum.inl i) | some b => w (Sum.inr ⟨i, b⟩)))))
    have hcore_eq : ((coreL (fun i => w' (Sum.inl i)) : ℤ) : ℝ) = -((coreL (fun i => w (Sum.inl i)) : ℤ) : ℝ) := by
      exact_mod_cast (by rw [hx, hdp.1] : coreL (fun i => w' (Sum.inl i)) = -coreL (fun i => w (Sum.inl i)))
    dsimp only
    rw [hcore_eq, neg_add]
    refine congrArg (fun t => -((coreL fun i => w (Sum.inl i) : ℤ) : ℝ) + t) ?_
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hsum_eq.trans ?_)
    · exact congrArg₂ (· * ·) rfl (congrArg (fun u => boolSign (R.B u)) (funext fun o => by cases o <;> rfl))
    · exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
        congrArg₂ (· * ·) rfl (congrArg (fun u => boolSign (R.B u)) (funext fun o => by cases o <;> rfl)))

lemma SelfDualMarked.agWrap_spec (C : ℝ) (R : SelfDualMarked) :
    let K : (Fin 9 → Bool) → ℝ := coreCond (fun _ => 0) (fun _ => R.m)
    R.agWrap.m = (57 + R.m) / 256 ∧
    R.agWrap.psi0 C =
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB (fun _ => 0) K S)) +
      144 / 256 - 266 * C / 256 + 9 / 256 * (R.psi0 C - entTerm R.m - 16 * R.m ^ 2) := by
  intro K
  have hspec := agInject_spec C (β := fun _ => R.β) (x := fun _ => 0) (y := fun _ => 0)
    vb0 vb0 (B := fun _ => R.B) (fun _ => R.hmono)
  have hmp := fun _ : Fin 9 => R.mean_piv_at (by norm_num : |(0 : ℝ)| < 1)
  have hz0 : ∀ i : Fin 9, expBoolB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B = 0 := fun i => by
    rw [(hmp i).2, mul_zero]
  have ha0 : ∀ i : Fin 9, pivB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B none = R.m := fun i => (hmp i).1
  have hKeq : coreCond (fun _ => expBoolB (Option.elim' 0 (fun _ => 0)) R.B -
      pivB (Option.elim' 0 (fun _ => 0)) R.B none * 0)
      (fun _ => pivB (Option.elim' 0 (fun _ => 0)) R.B none) = K := by
    simp only [K, mul_zero, sub_zero]
    rw [show expBoolB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B = 0 from hz0 0,
        show pivB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B none = R.m from ha0 0]
  have hK_piv : ∀ i : Fin 9, fhatB (fun _ => 0) K {i} = (57 + R.m) / 256 := by
    intro i; unfold K coreCond; rw [fhatB_add, fhatB_zero_coreL_singleton, fhatB_sum]
    have hpt : ∀ j : Fin 9, fhatB (fun _ => 0) (fun z => indEdgeR j z * (0 + R.m * boolSign (z j))) {i} =
        if j = i then R.m / 256 else 0 := by
      intro j
      have hc := fhatB_indEdge_mul_coord vb0 j 0 R.m {i}
      have hrew : (fun z => indEdgeR j z * (0 + R.m * boolSign (z j))) =
          (fun z => indEdgeR j z * (0 + boolSign (z j) * R.m)) := by funext z; ring
      rw [hrew, hc]
      by_cases hji : j = i
      · subst hji; simp only [Finset.mem_singleton, ↓reduceIte, Finset.erase_singleton,
          fhatB_indEdge vb0, Finset.notMem_empty, edgeQ, Finset.prod_empty, mul_one]; norm_num; ring
      · simp only [Finset.mem_singleton, hji, ↓reduceIte, zero_mul, add_zero, mul_zero]
    simp only [hpt, Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ, ↓reduceIte]; ring
  have hK_empty : expB (fun _ => 0) K = 0 := by
    rw [← fhatB_empty]; unfold K coreCond; rw [fhatB_add, fhatB_zero_coreL_empty, fhatB_sum, zero_add]
    apply Finset.sum_eq_zero; intro j _
    have hc := fhatB_indEdge_mul_coord vb0 j 0 R.m ∅
    have hrew : (fun z => indEdgeR j z * (0 + R.m * boolSign (z j))) =
        (fun z => indEdgeR j z * (0 + boolSign (z j) * R.m)) := by funext z; ring
    rw [hrew, hc]; simp
  have hQ0 : ∀ i : Fin 9, edgeQ (fun _ => 0) i = 1 / 256 := fun i => by simp [edgeQ]
  have hE0 : ∀ i : Fin 9, edgeEstar (fun _ => 0) i = 16 := by
    intro i; unfold edgeEstar binEnt2; rw [hQ0 i]
    have hlog : Real.log ((1 : ℝ) / 256) / Real.log 2 = -8 := by
      rw [show (1 : ℝ) / 256 = ((2 : ℝ) ^ (8 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; rw [neg_div, mul_div_cancel_right₀ _ log2_ne]
    have hhalf : entH ((1 + 0) / 2) + entH (1 - (1 + 0) / 2) = 1 := by
      rw [show (1 + 0 : ℝ) / 2 = 2⁻¹ by norm_num, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
      simp only [entH, inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte, Real.log_inv]
      have := log2_ne; field_simp; ring
    rw [hlog]; simp only [hhalf, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have hsum0 : Sum.elim (fun _ : Fin 9 => (0 : ℝ)) (fun _ : (i : Fin 9) × R.β => (0 : ℝ)) =
      (fun _ : Option R.agWrap.β => (0 : ℝ)) ∘ agOptEquiv R.β := by
    funext w; cases w <;> rfl
  constructor
  · have h := hspec.2.1 0
    dsimp only at h; rw [hKeq, hK_piv 0, hsum0] at h
    have htr := pivB_transport (agOptEquiv R.β) (x := fun _ => (0 : ℝ)) vb0
      (agInject fun _ => R.B) (Sum.inl 0)
    have h0 : R.agWrap.m =
        @pivB _ (instFintypeOption) (inferInstance) (fun _ : Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β) => (0 : ℝ))
          (fun u => agInject (fun _ => R.B) (u ∘ agOptEquiv R.β)) (agOptEquiv R.β (Sum.inl 0)) := by
      have ha0 : agOptEquiv R.β (Sum.inl 0) = none := by simp [agOptEquiv]
      rw [ha0]
      change @pivB (Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β)) _ _ _ _ none = _
      congr 1
    rw [h0, htr]
    have heq : pivB ((fun _ : Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β) => (0 : ℝ)) ∘ agOptEquiv R.β)
        (agInject fun _ => R.B) (Sum.inl 0) = (57 + R.m) / 256 / Real.sqrt (1 - 0 ^ 2) := by
      convert h using 1; congr 1
    rw [heq]; norm_num
  · have h := hspec.2.2.2
    dsimp only at h; rw [hKeq, hK_empty, hsum0] at h
    have hz0' : expBoolB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B = 0 := hz0 0
    have ha0' : pivB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B none = R.m := ha0 0
    have hpriv : ∀ i : Fin 9, edgeQ (fun _ => 0) i * privTerm C 0 R.m (R.psi0 C) 0 (edgeEstar (fun _ => 0) i) =
        (1 / 256 : ℝ) * (R.psi0 C - entTerm R.m - C * (1 - R.m) + (1 - R.m ^ 2) * 16) := by
      intro i; rw [hQ0 i, hE0 i]; unfold privTerm; dsimp only
      rw [show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, entH_one, one_mul, one_mul, ← entTerm_eq_entH]; ring
    have hp1 : ∀ i : Fin 9, (1 - (0 : ℝ) ^ 2) * (fhatB (fun _ => 0) K {i} / Real.sqrt (1 - (0 : ℝ) ^ 2)) =
        (57 + R.m) / 256 := fun i => by rw [hK_piv i]; norm_num
    have hps_eq : ∀ i : Fin 9,
        edgeQ (fun _ => 0) i * privTerm C
          (expBoolB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B)
          (pivB (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B none)
          (psiB C (Option.elim' (0 : ℝ) (fun _ : R.β => (0 : ℝ))) R.B) 0 (edgeEstar (fun _ => 0) i) =
        (1 / 256 : ℝ) * (R.psi0 C - entTerm R.m - C * (1 - R.m) + (1 - R.m ^ 2) * 16) := by
      intro i; rw [hz0', ha0', R.opt_eq_zero]; exact hpriv i
    rw [Finset.sum_congr rfl (fun i _ => hp1 i), Finset.sum_congr rfl (fun i _ => hps_eq i),
        show (1 : ℝ) - 0 ^ 2 = 1 by norm_num, entH_one] at h
    have htr := psiB_transport C (agOptEquiv R.β)
      (fun _ : Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β) => (0 : ℝ)) (agInject fun _ => R.B)
    have h0 : R.agWrap.psi0 C =
        psiB C ((fun _ : Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β) => (0 : ℝ)) ∘ agOptEquiv R.β)
          (agInject fun _ => R.B) := by
      rw [← htr]
      change @psiB C (Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β)) _ _ _ _ = _
      congr 1
    have h1 : psiB C ((fun _ : Option ({i : Fin 9 // i ≠ 0} ⊕ Fin 9 × R.β) => (0 : ℝ)) ∘ agOptEquiv R.β)
        (agInject fun _ => R.B) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB (fun _ => 0) K S) - 0 -
        C * ((∑ _i : Fin 9, (57 + R.m) / 256) - 1 + 0 ^ 2) +
        ∑ _i : Fin 9, 1 / 256 * (R.psi0 C - entTerm R.m - C * (1 - R.m) + (1 - R.m ^ 2) * 16) := by
      convert h using 1; congr 1
    rw [h0, h1]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]; ring

def baseR : Nat → SelfDualMarked
  | 0 => SelfDualMarked.r0
  | j + 1 =>
    let W := (baseR j).agWrap
    W.chain (W.chain (W.chain W))

def baseW (j : Nat) : SelfDualMarked := (baseR j).agWrap

lemma baseR_succ_spec (C : ℝ) (j : Nat) :
    (baseR (j + 1)).m = (baseW j).m ^ 4 ∧
    (baseR (j + 1)).psi0 C = (1 + (baseW j).m + (baseW j).m ^ 2 + (baseW j).m ^ 3) * (baseW j).psi0 C := by
  set W := baseW j
  have c1 := W.chain_spec C W
  have c2 := W.chain_spec C (W.chain W)
  have c3 := W.chain_spec C (W.chain (W.chain W))
  rw [c1.1, c1.2] at c2
  rw [c2.1, c2.2] at c3
  change (W.chain (W.chain (W.chain W))).m = _ ∧ (W.chain (W.chain (W.chain W))).psi0 C = _
  rw [c3.1, c3.2]; constructor <;> ring

end C71a

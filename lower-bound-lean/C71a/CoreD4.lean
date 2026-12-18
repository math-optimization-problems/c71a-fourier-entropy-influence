module

public import C71a.CoreEval

@[expose] public section

namespace C71a


def sigBias {α : Type} [DecidableEq α] (sig : Finset α) (b : ℝ) (i : α) : ℝ :=
  if i ∈ sig then b else 0

private lemma sigBias_empty {α : Type} [DecidableEq α] (b : ℝ) :
    sigBias (∅ : Finset α) b = fun _ => 0 :=
  funext fun x => ite_eq_right (Finset.notMem_empty x)

lemma validBias_sigBias {α : Type} [DecidableEq α] (sig : Finset α) {b : ℝ} (hb : |b| < 1) :
    ValidBias (sigBias sig b) := fun i => by unfold sigBias; split <;> [exact hb; norm_num]

lemma abs_lt_one_of_B {b : ℝ} (hb : IMem B_INT b) : |b| < 1 := by
  rw [abs_of_pos (b_pos_of_mem hb)]; exact iMem_lt_one_of_hi hb (by decide)

lemma validBias_bias3 {x0 xU xV : ℝ} (h0 : |x0| < 1) (hU : |xU| < 1) (hV : |xV| < 1) :
    ValidBias (bias3 x0 xU xV) := fun i => by
  unfold bias3; split; exact h0; split; exact hV; exact hU

structure MonGate where
  α : Type
  [instF : Fintype α]
  [instD : DecidableEq α]
  fn : (α → Bool) → Bool
  hmono : IsMonotoneOn fn

attribute [instance] MonGate.instF MonGate.instD

noncomputable def MonGate.mean0 (G : MonGate) : ℝ := expBoolB (fun _ => 0) G.fn
noncomputable def MonGate.psi0 (G : MonGate) : ℝ := psiB C_REAL (fun _ => 0) G.fn
noncomputable def MonGate.lyap (G : MonGate) : ℝ := G.psi0 / G.mean0 + A_LYAP_R * G.mean0

structure SigGate where
  α : Type
  [instF : Fintype α]
  [instD : DecidableEq α]
  sig : Finset α
  fn : (α → Bool) → Bool
  hmono : IsMonotoneOn fn

attribute [instance] SigGate.instF SigGate.instD

noncomputable def SigGate.mean (G : SigGate) (b : ℝ) : ℝ := expBoolB (sigBias G.sig b) G.fn
noncomputable def SigGate.deriv (G : SigGate) (b : ℝ) : ℝ :=
  ∑ i ∈ G.sig, pivB (sigBias G.sig b) G.fn i
noncomputable def SigGate.psi (G : SigGate) (b : ℝ) : ℝ := psiB C_REAL (sigBias G.sig b) G.fn

structure MarkedSigGate where
  β : Type
  [instF : Fintype β]
  [instD : DecidableEq β]
  sig : Finset β
  fn : (Option β → Bool) → Bool
  hmono : IsMonotoneOn fn

attribute [instance] MarkedSigGate.instF MarkedSigGate.instD

noncomputable def MarkedSigGate.mean (M : MarkedSigGate) (x b : ℝ) : ℝ :=
  expBoolB (Option.elim' x (sigBias M.sig b)) M.fn
noncomputable def MarkedSigGate.mark (M : MarkedSigGate) (x b : ℝ) : ℝ :=
  pivB (Option.elim' x (sigBias M.sig b)) M.fn none
noncomputable def MarkedSigGate.deriv (M : MarkedSigGate) (x b : ℝ) : ℝ :=
  ∑ i ∈ M.sig, pivB (Option.elim' x (sigBias M.sig b)) M.fn (some i)
noncomputable def MarkedSigGate.psi (M : MarkedSigGate) (x b : ℝ) : ℝ :=
  psiB C_REAL (Option.elim' x (sigBias M.sig b)) M.fn

def SelfDualMarked.toMarked (R : SelfDualMarked) : MarkedSigGate where
  β := R.β; sig := ∅; fn := R.B; hmono := R.hmono

lemma SelfDualMarked.toMarked_spec (R : SelfDualMarked) {x : ℝ} (hx : |x| < 1) (b : ℝ) :
    R.toMarked.mean x b = R.m * x ∧ R.toMarked.mark x b = R.m ∧
    R.toMarked.deriv x b = 0 ∧
    R.toMarked.psi x b = psiB C_REAL (Option.elim' x (fun _ : R.β => (0 : ℝ))) R.B := by
  have hopt : Option.elim' x (sigBias R.toMarked.sig b) = Option.elim' x (fun _ : R.β => (0 : ℝ)) := by
    funext o; cases o with
    | none => rfl
    | some v => exact congrFun (sigBias_empty b) v
  have hmp := R.mean_piv_at hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · change expBoolB _ R.B = _; rw [hopt]; exact hmp.2
  · change pivB _ R.B none = _; rw [hopt]; exact hmp.1
  · simp [MarkedSigGate.deriv, SelfDualMarked.toMarked]
  · change psiB C_REAL _ R.B = _; rw [hopt]

def SigGate.id0 : SigGate where
  α := Unit; sig := ∅; fn := idGate; hmono := (idGate_spec 0 0 (by norm_num)).1

def SigGate.id1 : SigGate where
  α := Unit; sig := {()}; fn := idGate; hmono := (idGate_spec 0 0 (by norm_num)).1

lemma SigGate.id0_spec (b : ℝ) :
    SigGate.id0.mean b = 0 ∧ SigGate.id0.deriv b = 0 ∧ SigGate.id0.psi b = 0 := by
  have h := idGate_spec C_REAL 0 (by norm_num)
  have hs : sigBias SigGate.id0.sig b = fun _ => 0 := by
    funext u; exact ite_eq_right (Finset.notMem_empty u)
  refine ⟨?_, ?_, ?_⟩
  · unfold SigGate.mean; rw [hs]; exact h.2.1
  · simp [SigGate.deriv, SigGate.id0]
  · unfold SigGate.psi; rw [hs]; exact h.2.2.2

lemma SigGate.id1_spec {b : ℝ} (hb : |b| < 1) :
    SigGate.id1.mean b = b ∧ SigGate.id1.deriv b = 1 ∧ SigGate.id1.psi b = 0 := by
  have h := idGate_spec C_REAL b hb
  have hs : sigBias SigGate.id1.sig b = fun _ => b := by
    funext u; cases u; exact ite_eq_left (Finset.mem_singleton_self ())
  refine ⟨?_, ?_, ?_⟩
  · unfold SigGate.mean; rw [hs]; exact h.2.1
  · change ∑ i ∈ ({()} : Finset Unit), pivB (sigBias ({()} : Finset Unit) b) idGate i = 1
    rw [Finset.sum_singleton, show sigBias ({()} : Finset Unit) b = fun _ => b by funext u; cases u; simp [sigBias]]
    exact h.2.2.1
  · unfold SigGate.psi; rw [hs]; exact h.2.2.2

private lemma sum_filter_sigma {α : Type} [Fintype α] [DecidableEq α] {β : α → Type}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (s : (i : α) → Finset (β i)) (g : (i : α) → β i → ℝ) :
    ∑ p ∈ Finset.univ.filter (fun p : (i : α) × β i => p.2 ∈ s p.1), g p.1 p.2 =
      ∑ i : α, ∑ a ∈ s i, g i a := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_filter]; congr 1; ext a; simp

def plugMany {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → Bool) → Bool) (hf : IsMonotoneOn f) (G : α → SigGate) : SigGate where
  α := (i : α) × (G i).α
  sig := Finset.univ.filter fun p => p.2 ∈ (G p.1).sig
  fn := sigmaCompose f (fun i => (G i).fn)
  hmono := sigmaCompose_mono hf (fun i => (G i).hmono)

lemma plugMany_spec {α : Type} [Fintype α] [DecidableEq α]
    {f : (α → Bool) → Bool} (hf : IsMonotoneOn f) (G : α → SigGate)
    {b : ℝ} (hb : |b| < 1) (hx : ValidBias (fun i => (G i).mean b)) :
    let x := fun i => (G i).mean b
    (plugMany f hf G).mean b = expBoolB x f ∧
    (plugMany f hf G).deriv b = ∑ i : α, pivB x f i * (G i).deriv b ∧
    (plugMany f hf G).psi b = psiB C_REAL x f + ∑ i : α, pivB x f i * (G i).psi b := by
  intro x
  let sigP : Finset ((i : α) × (G i).α) := Finset.univ.filter fun p => p.2 ∈ (G p.1).sig
  have hyi : ∀ i : α, (fun a => sigBias sigP b ⟨i, a⟩) = sigBias (G i).sig b := fun i => by
    funext a; simp only [sigBias, sigP, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx' : (fun i => expBoolB (fun a => sigBias sigP b ⟨i, a⟩) (G i).fn) = x := by
    funext i; rw [hyi i]; rfl
  obtain ⟨_, hmean, hpiv, hpsi⟩ := sigmaCompose_spec C_REAL (α := α) (β := fun i => (G i).α)
    (y := sigBias sigP b) (validBias_sigBias sigP hb) hf (fun i => (G i).hmono) (by rwa [hx'])
  refine ⟨?_, ?_, ?_⟩
  · change expBoolB (sigBias sigP b) (sigmaCompose f fun i => (G i).fn) = expBoolB x f
    rw [hmean, hx']
  · change ∑ p ∈ sigP, pivB (sigBias sigP b) (sigmaCompose f fun i => (G i).fn) p = _
    have hp : ∀ p : (i : α) × (G i).α,
        pivB (sigBias sigP b) (sigmaCompose f fun i => (G i).fn) p =
        pivB x f p.1 * pivB (sigBias (G p.1).sig b) (G p.1).fn p.2 := fun ⟨i, a⟩ => by
      have h1 := hpiv i a; dsimp only at h1; rw [hx', hyi i] at h1; exact h1
    rw [Finset.sum_congr rfl (fun p _ => hp p)]
    dsimp only [sigP]
    rw [sum_filter_sigma (s := fun i => (G i).sig) (g := fun i a => pivB x f i * pivB (sigBias (G i).sig b) (G i).fn a)]
    apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]; rfl
  · change psiB C_REAL (sigBias sigP b) (sigmaCompose f fun i => (G i).fn) = _
    rw [hpsi]; simp only [hyi]; rfl

def optPlugTy {β : Type} (G : β → SigGate) : Option β → Type
  | none => Unit
  | some i => (G i).α

instance {β : Type} (G : β → SigGate) (o : Option β) : Fintype (optPlugTy G o) :=
  match o with | none => inferInstanceAs (Fintype Unit) | some i => (G i).instF

instance {β : Type} (G : β → SigGate) (o : Option β) : DecidableEq (optPlugTy G o) :=
  match o with | none => inferInstanceAs (DecidableEq Unit) | some i => (G i).instD

def optPlugEquiv {β : Type} (G : β → SigGate) :
    ((o : Option β) × optPlugTy G o) ≃ Option ((i : β) × (G i).α) where
  toFun | ⟨none, ()⟩ => none | ⟨some i, a⟩ => some ⟨i, a⟩
  invFun | none => ⟨none, ()⟩ | some ⟨i, a⟩ => ⟨some i, a⟩
  left_inv | ⟨none, ()⟩ => rfl | ⟨some _, _⟩ => rfl
  right_inv | none => rfl | some ⟨_, _⟩ => rfl

def optPlugFn {β : Type} (G : β → SigGate) : (o : Option β) → (optPlugTy G o → Bool) → Bool
  | none => idGate
  | some i => (G i).fn

def plugMarked (M : MarkedSigGate) (G : M.β → SigGate) : MarkedSigGate where
  β := (i : M.β) × (G i).α
  sig := Finset.univ.filter fun p => p.2 ∈ (G p.1).sig
  fn := fun w => sigmaCompose M.fn (optPlugFn G) (w ∘ optPlugEquiv G)
  hmono := isMonotoneOn_transport (optPlugEquiv G) (sigmaCompose_mono M.hmono (fun o => by
    cases o with | none => exact (idGate_spec 0 0 (by norm_num)).1 | some i => exact (G i).hmono))

lemma plugMarked_spec (M : MarkedSigGate) (G : M.β → SigGate) {xm b : ℝ}
    (hxm : |xm| < 1) (hb : |b| < 1) (hx : ValidBias (fun i => (G i).mean b)) :
    let u : Option M.β → ℝ := Option.elim' xm (fun i => (G i).mean b)
    (plugMarked M G).mean xm b = expBoolB u M.fn ∧
    (plugMarked M G).mark xm b = pivB u M.fn none ∧
    (plugMarked M G).deriv xm b = ∑ i : M.β, pivB u M.fn (some i) * (G i).deriv b ∧
    (plugMarked M G).psi xm b = psiB C_REAL u M.fn + ∑ i : M.β, pivB u M.fn (some i) * (G i).psi b := by
  intro u
  let sigP : Finset ((i : M.β) × (G i).α) := Finset.univ.filter fun p => p.2 ∈ (G p.1).sig
  let w : Option ((i : M.β) × (G i).α) → ℝ := Option.elim' xm (sigBias sigP b)
  have hw : ValidBias w := validBias_elim_opt hxm (validBias_sigBias sigP hb)
  have hwi : ∀ i : M.β, (fun a : (G i).α => (w ∘ optPlugEquiv G) ⟨some i, a⟩) = sigBias (G i).sig b := fun i => by
    funext a; simp only [Function.comp_apply, optPlugEquiv, Equiv.coe_fn_mk, w, Option.elim', sigBias, sigP,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hw0 : (fun a : Unit => (w ∘ optPlugEquiv G) ⟨none, a⟩) = fun _ => xm := funext fun () => rfl
  have hu_eq : (fun o : Option M.β => expBoolB (fun a : optPlugTy G o => (w ∘ optPlugEquiv G) ⟨o, a⟩)
      (optPlugFn G o)) = u := by
    funext o; cases o with
    | none =>
      dsimp only [u, Option.elim', optPlugFn]
      change expBoolB (fun a : Unit => (w ∘ optPlugEquiv G) ⟨none, a⟩) idGate = xm
      rw [hw0]; exact (idGate_spec C_REAL xm hxm).2.1
    | some i =>
      dsimp only [u, Option.elim', optPlugFn, SigGate.mean]
      change expBoolB (fun a : (G i).α => (w ∘ optPlugEquiv G) ⟨some i, a⟩) (G i).fn = _
      exact congrArg (fun y => expBoolB y (G i).fn) (hwi i)
  have hsp := sigmaCompose_spec C_REAL (β := optPlugTy G) (G := optPlugFn G)
    (y := w ∘ optPlugEquiv G) (fun p => hw _) M.hmono
    (fun o => by cases o with | none => exact (idGate_spec 0 0 (by norm_num)).1 | some i => exact (G i).hmono)
    (by rw [hu_eq]; exact validBias_elim_opt hxm hx)
  obtain ⟨_, hmean, hpiv, hpsi⟩ := hsp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr := expBoolB_transport (optPlugEquiv G) w (sigmaCompose M.fn (optPlugFn G))
    change expBoolB w (fun y => sigmaCompose M.fn (optPlugFn G) (y ∘ optPlugEquiv G)) = _
    rw [htr, hmean, hu_eq]
  · have htr := pivB_transport (optPlugEquiv G) hw (sigmaCompose M.fn (optPlugFn G)) ⟨none, ()⟩
    change pivB w (fun y => sigmaCompose M.fn (optPlugFn G) (y ∘ optPlugEquiv G)) (optPlugEquiv G ⟨none, ()⟩) = _
    rw [htr, hpiv none (), hu_eq]; dsimp only [optPlugFn]
    have h1 : pivB (fun a : optPlugTy G none => (w ∘ optPlugEquiv G) ⟨none, a⟩) idGate () = 1 := by
      change pivB (fun a : Unit => (w ∘ optPlugEquiv G) ⟨none, a⟩) idGate () = 1
      rw [hw0]; exact (idGate_spec C_REAL xm hxm).2.2.1
    rw [h1, mul_one]
  · have hpt : ∀ p : (i : M.β) × (G i).α,
        pivB w (fun y => sigmaCompose M.fn (optPlugFn G) (y ∘ optPlugEquiv G)) (some p) =
        pivB u M.fn (some p.1) * pivB (sigBias (G p.1).sig b) (G p.1).fn p.2 := fun ⟨i, a⟩ => by
      have htr := pivB_transport (optPlugEquiv G) hw (sigmaCompose M.fn (optPlugFn G)) ⟨some i, a⟩
      change pivB w _ (optPlugEquiv G ⟨some i, a⟩) = _
      rw [htr, hpiv (some i) a, hu_eq]; dsimp only [optPlugFn]; congr 1
      change pivB (fun x : (G i).α => (w ∘ optPlugEquiv G) ⟨some i, x⟩) (G i).fn a = _
      exact congrArg (fun y => pivB y (G i).fn a) (hwi i)
    change ∑ p ∈ sigP, pivB w (fun y => sigmaCompose M.fn (optPlugFn G) (y ∘ optPlugEquiv G)) (some p) = _
    rw [Finset.sum_congr rfl (fun p _ => hpt p)]
    dsimp only [sigP]
    rw [sum_filter_sigma (s := fun i => (G i).sig)
      (g := fun i a => pivB u M.fn (some i) * pivB (sigBias (G i).sig b) (G i).fn a)]
    apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]; rfl
  · have htr := psiB_transport C_REAL (optPlugEquiv G) w (sigmaCompose M.fn (optPlugFn G))
    change psiB C_REAL w (fun y => sigmaCompose M.fn (optPlugFn G) (y ∘ optPlugEquiv G)) = _
    rw [htr, hpsi, hu_eq, Fintype.sum_option]
    have h0 : psiB C_REAL (fun a : optPlugTy G none => (w ∘ optPlugEquiv G) ⟨none, a⟩) idGate = 0 := by
      change psiB C_REAL (fun a : Unit => (w ∘ optPlugEquiv G) ⟨none, a⟩) idGate = 0
      rw [hw0]; exact (idGate_spec C_REAL xm hxm).2.2.2
    dsimp only [optPlugFn]; rw [h0, mul_zero, zero_add]
    refine congrArg (psiB C_REAL u M.fn + ·)
      (Finset.sum_congr rfl fun i _ => congrArg (pivB u M.fn (some i) * ·) ?_)
    change psiB C_REAL (fun x : (G i).α => (w ∘ optPlugEquiv G) ⟨some i, x⟩) (G i).fn =
      psiB C_REAL (sigBias (G i).sig b) (G i).fn
    exact congrArg (fun y => psiB C_REAL y (G i).fn) (hwi i)

lemma chainOpt_mono {α β : Type} {A : (Option α → Bool) → Bool} {B : (Option β → Bool) → Bool}
    (hA : IsMonotoneOn A) (hB : IsMonotoneOn B) : IsMonotoneOn (chainOpt A B) := by
  intro x y hxy; unfold chainOpt; apply hA; intro o; cases o with
  | none => exact hB _ _ (fun p => by cases p <;> simp [hxy])
  | some a => exact hxy (some (Sum.inr a))

def chainMarked (A B : MarkedSigGate) : MarkedSigGate where
  β := B.β ⊕ A.β
  sig := Finset.univ.filter fun x => (match x with | Sum.inl b => decide (b ∈ B.sig) | Sum.inr a => decide (a ∈ A.sig)) = true
  fn := chainOpt A.fn B.fn
  hmono := chainOpt_mono A.hmono B.hmono

lemma chainMarked_spec (A B : MarkedSigGate) {xm b : ℝ}
    (hxm : |xm| < 1) (hb : |b| < 1) (hzm : |B.mean xm b| < 1) :
    (chainMarked A B).mean xm b = A.mean (B.mean xm b) b ∧
    (chainMarked A B).mark xm b = A.mark (B.mean xm b) b * B.mark xm b ∧
    (chainMarked A B).deriv xm b = A.mark (B.mean xm b) b * B.deriv xm b + A.deriv (B.mean xm b) b ∧
    (chainMarked A B).psi xm b = A.psi (B.mean xm b) b + A.mark (B.mean xm b) b * B.psi xm b := by
  let sigC : Finset (B.β ⊕ A.β) := Finset.univ.filter fun x =>
    (match x with | Sum.inl b => decide (b ∈ B.sig) | Sum.inr a => decide (a ∈ A.sig)) = true
  have hsb : sigBias sigC b = Sum.elim (sigBias B.sig b) (sigBias A.sig b) := by
    funext x; cases x <;> simp [sigBias, sigC]
  obtain ⟨_, hmean, hmark, hpB, hpA, hpsi⟩ := chainOpt_spec C_REAL A.hmono B.hmono hxm
    (validBias_sigBias B.sig hb) (validBias_sigBias A.sig hb) hzm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change expBoolB (Option.elim' xm (sigBias sigC b)) (chainOpt A.fn B.fn) = _
    rw [hsb]; exact hmean
  · change pivB (Option.elim' xm (sigBias sigC b)) (chainOpt A.fn B.fn) none = _
    rw [hsb]; exact hmark
  · change ∑ x ∈ sigC, pivB (Option.elim' xm (sigBias sigC b)) (chainOpt A.fn B.fn) (some x) = _
    rw [hsb]; dsimp only [sigC]; rw [Finset.sum_filter, Fintype.sum_sum_type]
    have s1 : ∑ x : B.β, (if decide (x ∈ B.sig) = true then
        pivB (Option.elim' xm (Sum.elim (sigBias B.sig b) (sigBias A.sig b)))
          (chainOpt A.fn B.fn) (some (Sum.inl x)) else 0) = A.mark (B.mean xm b) b * B.deriv xm b := by
      simp only [decide_eq_true_eq, ← Finset.sum_filter,
        show Finset.univ.filter (fun x : B.β => x ∈ B.sig) = B.sig by ext x; simp]
      rw [Finset.sum_congr rfl (fun x _ => hpB x), ← Finset.mul_sum]; rfl
    have s2 : ∑ x : A.β, (if decide (x ∈ A.sig) = true then
        pivB (Option.elim' xm (Sum.elim (sigBias B.sig b) (sigBias A.sig b)))
          (chainOpt A.fn B.fn) (some (Sum.inr x)) else 0) = A.deriv (B.mean xm b) b := by
      simp only [decide_eq_true_eq, ← Finset.sum_filter,
        show Finset.univ.filter (fun x : A.β => x ∈ A.sig) = A.sig by ext x; simp]
      rw [Finset.sum_congr rfl (fun x _ => hpA x)]; rfl
    exact congrArg₂ (· + ·) s1 s2
  · change psiB C_REAL (Option.elim' xm (sigBias sigC b)) (chainOpt A.fn B.fn) = _
    rw [hsb]; exact hpsi

def agMarkedEquiv (β : Fin 9 → Type) :
    (Fin 9 ⊕ (i : Fin 9) × β i) ≃ Option ({i : Fin 9 // i ≠ 0} ⊕ (i : Fin 9) × β i) where
  toFun | Sum.inl i => if h : i = 0 then none else some (Sum.inl ⟨i, h⟩) | Sum.inr p => some (Sum.inr p)
  invFun | none => Sum.inl 0 | some (Sum.inl i) => Sum.inl i.1 | some (Sum.inr p) => Sum.inr p
  left_inv | Sum.inl i => by by_cases h : i = 0 <;> simp [h] | Sum.inr _ => rfl
  right_inv | none => rfl | some (Sum.inl ⟨i, h⟩) => by simp [h] | some (Sum.inr _) => rfl

def agMarked (E : Fin 9 → MarkedSigGate) : MarkedSigGate where
  β := {i : Fin 9 // i ≠ 0} ⊕ (i : Fin 9) × (E i).β
  sig := Finset.univ.filter fun x => (match x with | Sum.inl _ => false | Sum.inr ⟨i, a⟩ => decide (a ∈ (E i).sig)) = true
  fn := fun w => agInject (fun i => (E i).fn) (w ∘ agMarkedEquiv (fun i => (E i).β))
  hmono := isMonotoneOn_transport (agMarkedEquiv _) (agInject_mono fun i => (E i).hmono)

def agSimpleMarked (R : SelfDualMarked) : MarkedSigGate := agMarked (fun _ => R.toMarked)

lemma agSimple_eval (R : SelfDualMarked) {x0 xU xV : ℝ}
    (hx0 : |x0| < 1) (hxU : |xU| < 1) (hxV : |xV| < 1) :
    let x := bias3 x0 xU xV
    let f := agInject (fun _ : Fin 9 => R.B)
    let y : Fin 9 ⊕ (_i : Fin 9) × R.β → ℝ := Sum.elim x (fun _ => 0)
    expBoolB y f = coreFhat 0 R.m 0 0 x0 xU xV ∅ ∧
    pivB y f (Sum.inl 0) = coreFhat 0 R.m 0 0 x0 xU xV {0} ∧
    (∀ i : Fin 9, i ≠ 0 → isV i = false → pivB y f (Sum.inl i) = coreFhat 0 R.m 0 0 x0 xU xV {1}) ∧
    (∀ i : Fin 9, isV i = true → pivB y f (Sum.inl i) = coreFhat 0 R.m 0 0 x0 xU xV {4}) ∧
    psiB C_REAL y f = psiCoreR (fun _ => 0) (fun _ => R.m) x +
      edgeQ x 0 * privTerm C_REAL (R.m * x0) R.m (psiB C_REAL (Option.elim' x0 (fun _ : R.β => 0)) R.B) x0 (edgeEstar x 0) +
      4 * (edgeQ x 1 * privTerm C_REAL (R.m * xU) R.m (psiB C_REAL (Option.elim' xU (fun _ : R.β => 0)) R.B) xU (edgeEstar x 1)) +
      4 * (edgeQ x 4 * privTerm C_REAL (R.m * xV) R.m (psiB C_REAL (Option.elim' xV (fun _ : R.β => 0)) R.B) xV (edgeEstar x 4)) := by
  intro x f y
  have hvb := validBias_bias3 hx0 hxU hxV
  have hsp := agInject_spec C_REAL (β := fun _ : Fin 9 => R.β) hvb vb0 (fun _ => R.hmono)
  dsimp only at hsp
  have hmp : ∀ i : Fin 9, pivB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B none = R.m ∧
      expBoolB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B = R.m * x i :=
    fun i => R.mean_piv_at (hvb i)
  have ht : (fun i => expBoolB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B -
      pivB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B none * x i) = fun _ => 0 := by
    funext i; rw [(hmp i).1, (hmp i).2, sub_self]
  have ha : (fun i => pivB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B none) = fun _ => R.m :=
    funext fun i => (hmp i).1
  rw [ht, ha] at hsp
  have hK : coreCond (fun _ : Fin 9 => (0 : ℝ)) (fun _ : Fin 9 => R.m) =
      coreCond (fun i => 0 + if isV i then (0 : ℝ) else 0) (fun i => R.m + if isV i then (0 : ℝ) else 0) := by
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp.1, hK, ← coreFhat_empty_eq_expB 0 R.m 0 0 hvb]
  · rw [hsp.2.1 0, hK, ← coreFhat_single_eq 0 R.m 0 0 hvb 0]
  · intro i hi0 hiV; rw [hsp.2.1 i, hK, ← coreFhat_single_eq 0 R.m 0 0 hvb i,
      coreFhat_d4_U _ _ _ _ _ _ _ hi0 hiV]
  · intro i hiV; rw [hsp.2.1 i, hK, ← coreFhat_single_eq 0 R.m 0 0 hvb i,
      coreFhat_d4_V _ _ _ _ _ _ _ hiV]
  · rw [hsp.2.2.2]
    have hsum : ∑ i : Fin 9, edgeQ x i * privTerm C_REAL
        (expBoolB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B)
        (pivB (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B none)
        (psiB C_REAL (Option.elim' (x i) (fun _ : R.β => (0 : ℝ))) R.B) (x i) (edgeEstar x i) =
      edgeQ x 0 * privTerm C_REAL (R.m * x0) R.m (psiB C_REAL (Option.elim' x0 (fun _ : R.β => 0)) R.B) x0 (edgeEstar x 0) +
      4 * (edgeQ x 1 * privTerm C_REAL (R.m * xU) R.m (psiB C_REAL (Option.elim' xU (fun _ : R.β => 0)) R.B) xU (edgeEstar x 1)) +
      4 * (edgeQ x 4 * privTerm C_REAL (R.m * xV) R.m (psiB C_REAL (Option.elim' xV (fun _ : R.β => 0)) R.B) xV (edgeEstar x 4)) := by
      apply sum_fin9_split3
      · rw [(hmp 0).1, (hmp 0).2]; simp [x, bias3]
      · intro i hi0 hiV; rw [(hmp i).1, (hmp i).2, (edge_U_eq hi0 hiV).1, (edge_U_eq hi0 hiV).2]
        simp [x, bias3, hi0, hiV]
      · intro i hiV
        have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hiV
        rw [(hmp i).1, (hmp i).2, (edge_V_eq hiV).1, (edge_V_eq hiV).2]; simp [x, bias3, hi0, hiV]
    rw [hsum]; unfold psiCoreR; dsimp only; ring

def injectU (R : SelfDualMarked) (y : Option SigGate) : MarkedSigGate :=
  plugMarked (agSimpleMarked R) fun
    | Sum.inl i => if isV i.1 then SigGate.id0 else y.getD SigGate.id0
    | Sum.inr _ => SigGate.id0

lemma card_U_nz : (Finset.univ.filter fun i : {i : Fin 9 // i ≠ 0} => !isV i.1).card = 4 := by decide

lemma injectU_spec (R : SelfDualMarked) (y : Option SigGate) {x0 b : ℝ}
    (hx0 : |x0| < 1) (hb : |b| < 1)
    (hy : ∀ Y, y = some Y → |Y.mean b| < 1) :
    let Y := y.getD SigGate.id0
    let xU := Y.mean b
    let x := bias3 x0 xU 0
    (injectU R y).mean x0 b = coreFhat 0 R.m 0 0 x0 xU 0 ∅ ∧
    (injectU R y).mark x0 b = coreFhat 0 R.m 0 0 x0 xU 0 {0} ∧
    0 ≤ (injectU R y).mark x0 b ∧
    0 ≤ coreFhat 0 R.m 0 0 x0 xU 0 {1} ∧
    (injectU R y).deriv x0 b = 4 * coreFhat 0 R.m 0 0 x0 xU 0 {1} * Y.deriv b ∧
    (injectU R y).psi x0 b = psiCoreR (fun _ => 0) (fun _ => R.m) x +
      edgeQ x 0 * privTerm C_REAL (R.m * x0) R.m (psiB C_REAL (Option.elim' x0 (fun _ : R.β => 0)) R.B) x0 (edgeEstar x 0) +
      4 * (edgeQ x 1 * privTerm C_REAL (R.m * xU) R.m (psiB C_REAL (Option.elim' xU (fun _ : R.β => 0)) R.B) xU (edgeEstar x 1)) +
      4 * (edgeQ x 4 * privTerm C_REAL (R.m * 0) R.m (psiB C_REAL (Option.elim' 0 (fun _ : R.β => 0)) R.B) 0 (edgeEstar x 4)) +
      4 * coreFhat 0 R.m 0 0 x0 xU 0 {1} * Y.psi b := by
  intro Y xU x
  have hxU : |xU| < 1 := by
    cases y with
    | none => simp [xU, Y, SigGate.id0_spec]
    | some Y' => exact hy Y' rfl
  let G : (agSimpleMarked R).β → SigGate := fun
    | Sum.inl i => if isV i.1 then SigGate.id0 else Y
    | Sum.inr _ => SigGate.id0
  have hGvb : ValidBias (fun i => (G i).mean b) := fun i => by
    cases i with
    | inl i => dsimp only [G]; split_ifs <;> [simp [SigGate.id0_spec]; exact hxU]
    | inr _ => simp [G, SigGate.id0_spec]
  obtain ⟨hm, hmk, hd, hps⟩ := plugMarked_spec (agSimpleMarked R) G hx0 hb hGvb
  let u : Option ({i : Fin 9 // i ≠ 0} ⊕ (_i : Fin 9) × R.β) → ℝ := Option.elim' x0 (fun i => (G i).mean b)
  let e := agMarkedEquiv (fun _ : Fin 9 => R.β)
  have hu : u ∘ e = Sum.elim x (fun _ => 0) := by
    funext z; cases z with
    | inl i =>
      change u (if h : i = 0 then none else some (Sum.inl ⟨i, h⟩)) = x i
      by_cases h : i = 0
      · subst h; simp [u, x, bias3]
      · simp only [h, ↓reduceDIte, u, Option.elim', G, x, bias3]
        cases isV i <;> simp [SigGate.id0_spec, xU]
    | inr p =>
      change u (some (Sum.inr p)) = 0
      simp [u, G, (SigGate.id0_spec b).1]
  have hvu : ValidBias u := validBias_elim_opt hx0 hGvb
  have hvy : ValidBias (Sum.elim x (fun _ : (_i : Fin 9) × R.β => (0 : ℝ))) :=
    validBias_elim_sum (validBias_bias3 hx0 hxU (by norm_num : |(0 : ℝ)| < 1)) vb0
  have hsp := agSimple_eval R hx0 hxU (by norm_num : |(0 : ℝ)| < 1)
  have htr_m : expBoolB u (agSimpleMarked R).fn = expBoolB (Sum.elim x (fun _ => 0)) (agInject fun _ => R.B) := by
    have h := expBoolB_transport e u (agInject fun _ => R.B)
    rw [hu] at h; exact h
  have htr_p : ∀ i : Fin 9, pivB u (agSimpleMarked R).fn (e (Sum.inl i)) =
      pivB (Sum.elim x (fun _ => 0)) (agInject fun _ => R.B) (Sum.inl i) := fun i => by
    have h := pivB_transport e hvu (agInject fun _ => R.B) (Sum.inl i)
    rw [hu] at h; exact h
  have htr_s : psiB C_REAL u (agSimpleMarked R).fn =
      psiB C_REAL (Sum.elim x (fun _ => 0)) (agInject fun _ => R.B) := by
    have h := psiB_transport C_REAL e u (agInject fun _ => R.B)
    rw [hu] at h; exact h
  have hsum_G : ∀ (val : SigGate → ℝ), val SigGate.id0 = 0 →
      ∑ i : (agSimpleMarked R).β, pivB u (agSimpleMarked R).fn (some i) * val (G i) =
      4 * coreFhat 0 R.m 0 0 x0 xU 0 {1} * val Y := fun val hv0 => by
    change ∑ i : {i : Fin 9 // i ≠ 0} ⊕ (_i : Fin 9) × R.β, _ = _
    rw [Fintype.sum_sum_type]
    have hr0 : ∑ p : (_i : Fin 9) × R.β, pivB u (agSimpleMarked R).fn (some (Sum.inr p)) * val (G (Sum.inr p)) = 0 := by
      simp [G, hv0]
    have hl : ∑ i : {i : Fin 9 // i ≠ 0}, pivB u (agSimpleMarked R).fn (some (Sum.inl i)) * val (G (Sum.inl i)) =
        4 * coreFhat 0 R.m 0 0 x0 xU 0 {1} * val Y := by
      have ht : ∀ i : {i : Fin 9 // i ≠ 0},
          pivB u (agSimpleMarked R).fn (some (Sum.inl i)) * val (G (Sum.inl i)) =
          if !isV i.1 then coreFhat 0 R.m 0 0 x0 xU 0 {1} * val Y else 0 := fun i => by
        cases hV : isV i.1
        · simp only [G, hV, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          have hp := htr_p i.1
          change pivB u (agSimpleMarked R).fn (if h : i.1 = 0 then none else some (Sum.inl ⟨i.1, h⟩)) = _ at hp
          simp only [i.2, ↓reduceDIte] at hp
          rw [hp, hsp.2.2.1 i.1 i.2 hV]
        · simp [G, hV, hv0]
      rw [Finset.sum_congr rfl (fun i _ => ht i), ← Finset.sum_filter, Finset.sum_const,
        card_U_nz, nsmul_eq_mul]; push_cast; ring
    exact (congrArg₂ (· + ·) hl hr0).trans (add_zero _)
  have hmk0 : (injectU R y).mark x0 b = coreFhat 0 R.m 0 0 x0 xU 0 {0} := by
    change (plugMarked (agSimpleMarked R) G).mark x0 b = _
    rw [hmk]; change pivB u (agSimpleMarked R).fn none = _
    have hp := htr_p 0
    change pivB u (agSimpleMarked R).fn none = _ at hp
    rw [hp, hsp.2.1]
  have hnn0 : 0 ≤ coreFhat 0 R.m 0 0 x0 xU 0 {0} := by
    rw [← hsp.2.1]; exact pivB_nonneg hvy (agInject_mono fun _ => R.hmono) (Sum.inl 0)
  have hnn1 : 0 ≤ coreFhat 0 R.m 0 0 x0 xU 0 {1} := by
    rw [← hsp.2.2.1 1 (by decide) (by decide)]
    exact pivB_nonneg hvy (agInject_mono fun _ => R.hmono) (Sum.inl 1)
  refine ⟨?_, hmk0, hmk0 ▸ hnn0, hnn1, ?_, ?_⟩
  · change (plugMarked (agSimpleMarked R) G).mean x0 b = _
    rw [hm]; change expBoolB u (agSimpleMarked R).fn = _; rw [htr_m, hsp.1]
  · change (plugMarked (agSimpleMarked R) G).deriv x0 b = _
    rw [hd]; change ∑ i : (agSimpleMarked R).β, pivB u (agSimpleMarked R).fn (some i) * (G i).deriv b = _
    exact hsum_G (fun g => g.deriv b) (SigGate.id0_spec b).2.1
  · change (plugMarked (agSimpleMarked R) G).psi x0 b = _
    rw [hps]; change psiB C_REAL u (agSimpleMarked R).fn + ∑ i : (agSimpleMarked R).β, pivB u (agSimpleMarked R).fn (some i) * (G i).psi b = _
    rw [htr_s, hsp.2.2.2.2, hsum_G (fun g => g.psi b) (SigGate.id0_spec b).2.2]


lemma simpleV0_sound {ln2 iv lgB : I} {j : Nat} {bd : BaseData} {x0j xUj : J} {x0 xU : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hbd : BaseOk j bd) (heq4 : BaseEq4Ok (baseR j))
    (hx0 : JMem x0j x0) (hxU : JMem xUj xU)
    (hok : (simpleV0 ln2 iv lgB bd x0j xUj).2.2.2.2.2 = true) :
    let s := simpleV0 ln2 iv lgB bd x0j xUj
    let R := baseR j
    (∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1) ∧
    (∀ b, IMem B_INT b → |coreFhat 0 R.m 0 0 (x0 b) (xU b) 0 ∅| < 1) ∧
    JMem s.1 (fun b => coreFhat 0 R.m 0 0 (x0 b) (xU b) 0 ∅) ∧
    JMem s.2.1 (fun b => coreFhat 0 R.m 0 0 (x0 b) (xU b) 0 {0}) ∧
    JMem s.2.2.1 (fun b => coreFhat 0 R.m 0 0 (x0 b) (xU b) 0 {1}) ∧
    JGe s.2.2.2.2.1 (fun b =>
      let x := bias3 (x0 b) (xU b) 0
      psiCoreR (fun _ => 0) (fun _ => R.m) x +
        edgeQ x 0 * privTerm C_REAL (R.m * x0 b) R.m (psiB C_REAL (Option.elim' (x0 b) (fun _ : R.β => 0)) R.B) (x0 b) (edgeEstar x 0) +
        4 * (edgeQ x 1 * privTerm C_REAL (R.m * xU b) R.m (psiB C_REAL (Option.elim' (xU b) (fun _ : R.β => 0)) R.B) (xU b) (edgeEstar x 1)) +
        4 * (edgeQ x 4 * privTerm C_REAL (R.m * 0) R.m (psiB C_REAL (Option.elim' 0 (fun _ : R.β => 0)) R.B) 0 (edgeEstar x 4))) := by
  intro s R; dsimp only [s]; unfold simpleV0 at hok ⊢; dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hbdx, hu1, hu, hp0, hp1, _, hpsi⟩ :=
    coreD4LD_sound hln2 hiv hlgB hbd.2.2.2.2.2 hbd.1 hx0 hxU hok.1.1.1.1.1.1
  obtain ⟨_, hQ0, hE0⟩ := edge0_sound hiv hxU jMem_zero hok.1.1.1.1.1.2 x0 (fun b hb => (hbdx b hb).1)
  obtain ⟨_, hQ1, hE1⟩ := edge1_sound hiv hx0 hxU jMem_zero hok.1.1.1.1.2
  obtain ⟨_, hQ4, hE4⟩ := edge4_sound hiv hx0 hxU jMem_zero hok.1.1.1.2
  obtain ⟨_, hpl0⟩ := plainStep_sound hbd heq4 hx0 hE0 hok.1.1.2
  obtain ⟨_, hpl1⟩ := plainStep_sound hbd heq4 hxU hE1 hok.1.2
  obtain ⟨_, hpl4⟩ := plainStep_sound hbd heq4 jMem_zero hE4 hok.2
  have hQpos : ∀ i : Fin 9, ∀ b, IMem B_INT b → 0 ≤ edgeQ (bias3 (x0 b) (xU b) 0) i := fun i b hb =>
    (edgeQ_pos (validBias_bias3 (hbdx b hb).1 (hbdx b hb).2 (by norm_num)) i).le
  refine ⟨hbdx, hu1, hu, hp0, hp1, ?_⟩
  have ht0 := jGe_mul_nonneg hQ0 (hQpos 0) hpl0
  have ht1 := jGe_mulI_nonneg (jGe_mul_nonneg hQ1 (hQpos 1) hpl1) (by omega : (0 : Int) ≤ 4)
  have ht4 := jGe_mulI_nonneg (jGe_mul_nonneg hQ4 (hQpos 4) hpl4) (by omega : (0 : Int) ≤ 4)
  exact jGe_mono (jGe_add (jGe_add (jGe_mem_add hpsi ht0) ht1) ht4) (fun b _ => le_of_eq (by push_cast; ring))

def cornerGate : MarkedSigGate :=
  chainMarked (injectU (baseR 16) (some SigGate.id1))
    ((baseW 16).chain ((baseW 16).chain (baseW 16))).toMarked

def JValMem (j : J) (f : ℝ → ℝ) : Prop :=
  ∀ b, IMem B_INT b → ∃ c a e : ℝ, IMem j.1 c ∧ IMem j.2.1 a ∧ IMem j.2.2 e ∧ f b = c + a * b + e * b ^ 2

lemma jValMem_of_jMem {j : J} {f : ℝ → ℝ} (h : JMem j f) : JValMem j f := by
  obtain ⟨c, a, hc, ha, he⟩ := h
  exact fun b hb => let ⟨e, hhe, hf⟩ := he b hb; ⟨c, a, e, hc, ha, hhe, hf⟩

lemma jValMem_eval {j : J} {f : ℝ → ℝ} (h : JValMem j f) {b : ℝ} (hb : IMem B_INT b) :
    IMem (jVal B_INT j) (f b) := by
  obtain ⟨c, a, e, hc, ha, he, hf⟩ := h b hb
  rw [hf, show c + a * b + e * b ^ 2 = c + b * (a + b * e) by ring]
  exact iMem_add hc (iMem_mul hb (iMem_add ha (iMem_mul hb he)))

lemma jValMem_congr {j : J} {f g : ℝ → ℝ} (h : JValMem j f) (heq : ∀ b, IMem B_INT b → f b = g b) :
    JValMem j g := fun b hb =>
  let ⟨c, a, e, hc, ha, he, hf⟩ := h b hb; ⟨c, a, e, hc, ha, he, (heq b hb).symm.trans hf⟩

lemma jValMem_add {x y : J} {f g : ℝ → ℝ} (hx : JValMem x f) (hy : JValMem y g) :
    JValMem (jAdd x y) (fun b => f b + g b) := fun b hb => by
  obtain ⟨c1, a1, e1, hc1, ha1, he1, hf⟩ := hx b hb
  obtain ⟨c2, a2, e2, hc2, ha2, he2, hg⟩ := hy b hb
  exact ⟨c1 + c2, a1 + a2, e1 + e2, iMem_add hc1 hc2, iMem_add ha1 ha2, iMem_add he1 he2, by linarith⟩

lemma jValMem_mulI {x : J} {f : ℝ → ℝ} (hx : JValMem x f) (n : Int) :
    JValMem (jMulI x n) (fun b => f b * (n : ℝ)) := fun b hb => by
  obtain ⟨c, a, e, hc, ha, he, hf⟩ := hx b hb
  exact ⟨c * n, a * n, e * n, iMem_mulI hc n, iMem_mulI ha n, iMem_mulI he n, by dsimp only; rw [hf]; ring⟩

lemma jValMem_mul {x y : J} {f g : ℝ → ℝ} (hx : JValMem x f) (hy : JValMem y g) :
    JValMem (jMul x y) (fun b => f b * g b) := fun b hb => by
  obtain ⟨c1, a1, e1, hc1, ha1, he1, hf⟩ := hx b hb
  obtain ⟨c2, a2, e2, hc2, ha2, he2, hg⟩ := hy b hb
  rw [jMul_eq]
  exact ⟨c1 * c2, c1 * a2 + c2 * a1, c1 * e2 + c2 * e1 + (a1 + b * e1) * (a2 + b * e2),
    iMem_mul hc1 hc2, iMem_add (iMem_mul hc1 ha2) (iMem_mul hc2 ha1),
    iMem_add (iMem_add (iMem_mul hc1 he2) (iMem_mul hc2 he1))
      (iMem_mul (iMem_add ha1 (iMem_mul hb he1)) (iMem_add ha2 (iMem_mul hb he2))),
    by dsimp only; rw [hf, hg]; ring⟩

lemma jValMem_mulK_pt {x : J} {k : I} {f g : ℝ → ℝ}
    (hx : JValMem x f) (hg : ∀ b, IMem B_INT b → IMem k (g b)) :
    JValMem (jMulK x k) (fun b => f b * g b) := fun b hb => by
  obtain ⟨c, a, e, hc, ha, he, hf⟩ := hx b hb
  have hgb := hg b hb
  exact ⟨c * g b, a * g b, e * g b, iMem_mul hc hgb, iMem_mul ha hgb, iMem_mul he hgb, by dsimp only; rw [hf]; ring⟩

def MarkedOk (x : ℝ → ℝ) (zj aj psij dzj : J) (M : MarkedSigGate) : Prop :=
  JMem zj (fun b => M.mean (x b) b) ∧
  (∀ b, IMem B_INT b → |M.mean (x b) b| < 1) ∧
  JMem aj (fun b => M.mark (x b) b) ∧
  JGe psij (fun b => M.psi (x b) b) ∧
  JValMem dzj (fun b => M.deriv (x b) b)

def ValidEnv (env : Env) : Prop :=
  IMem env.1 (Real.log 2) ∧
  IMem env.2.1 (Real.log 2)⁻¹ ∧
  (∀ b, IMem B_INT b → IMem env.2.2.1 (Real.log b / Real.log 2)) ∧
  BaseOk 16 env.2.2.2.1 ∧
  BaseEq4Ok (baseR 16) ∧
  BaseOk 17 env.2.2.2.2.1 ∧
  BaseEq4Ok (baseR 17) ∧
  IMem env.2.2.2.2.2.1 (baseR 18).m ∧
  CtOk (baseR 18).m env.2.2.2.2.2.2.1 ∧
  AnchorOk env.2.2.2.2.2.2.2.1 ∧ IMem env.2.2.2.2.2.2.2.1.1 (baseR 17).m ∧
  AnchorOk env.2.2.2.2.2.2.2.2.1 ∧ IMem env.2.2.2.2.2.2.2.2.1.1 (baseR 18).m ∧
  MarkedOk (fun _ => 0) env.2.2.2.2.2.2.2.2.2.1 env.2.2.2.2.2.2.2.2.2.2.1
    env.2.2.2.2.2.2.2.2.2.2.2.2.1 env.2.2.2.2.2.2.2.2.2.2.2.2.2 cornerGate ∧
  JMem env.2.2.2.2.2.2.2.2.2.2.2.1 (fun b => cornerGate.mark 0 b - (baseR 17).m)

private lemma baseRun_sound {ln2 iv : I}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹) :
    ∀ (k j : Nat) (m fr : I),
      IMem m (baseR j).m → IMem fr ((baseR j).psi0 C_REAL) →
      (baseRun ln2 iv k m fr).2.2 = true →
      IMem (baseRun ln2 iv k m fr).1 (baseR (j + k)).m ∧
      IMem (baseRun ln2 iv k m fr).2.1 ((baseR (j + k)).psi0 C_REAL)
  | 0, j, m, fr, hm, hfr, _ => ⟨hm, hfr⟩
  | k + 1, j, m, fr, hm, hfr, hok => by
    simp only [baseRun, Bool.and_eq_true] at hok ⊢
    obtain ⟨_, hm', hfr'⟩ := baseStep_sound hln2 hiv hm hfr hok.1
    have hrec := baseRun_sound hln2 hiv k (j + 1) _ _ hm' hfr' hok.2
    rwa [show j + 1 + k = j + (k + 1) by omega] at hrec

private lemma mkCorner_ok {ln2 iv lgB : I} {Ab : BaseData}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hAb : BaseOk 16 Ab) (heq16 : BaseEq4Ok (baseR 16))
    (hok : (mkCorner ln2 iv lgB Ab).2.2.2.2.2 = true) :
    let cg := mkCorner ln2 iv lgB Ab
    MarkedOk (fun _ => 0) cg.1 cg.2.1 cg.2.2.2.1 cg.2.2.2.2.1 cornerGate ∧
    JMem cg.2.2.1 (fun b => cornerGate.mark 0 b - (baseR 17).m) := by
  unfold mkCorner at hok ⊢; dsimp only at hok ⊢
  obtain ⟨_, hzu1, hzu, hp0, hp1, hpsi0⟩ :=
    simpleV0_sound hln2 hiv hlgB hAb heq16 jMem_zero jMem_var hok
  set W3 := (baseW 16).chain ((baseW 16).chain (baseW 16))
  have hc1 := (baseW 16).chain_spec C_REAL (baseW 16)
  have hc2 := (baseW 16).chain_spec C_REAL ((baseW 16).chain (baseW 16))
  have hW3m : W3.m = (baseW 16).m ^ 3 := by change ((baseW 16).chain _).m = _; rw [hc2.1, hc1.1]; ring
  have hW3p : W3.psi0 C_REAL = (baseW 16).psi0 C_REAL * (1 + (baseW 16).m + (baseW 16).m ^ 2) := by
    change ((baseW 16).chain _).psi0 C_REAL = _; rw [hc2.2, hc1.2]; ring
  have hcg_spec : ∀ b, IMem B_INT b →
      cornerGate.mean 0 b = coreFhat 0 (baseR 16).m 0 0 0 b 0 ∅ ∧
      cornerGate.mark 0 b = coreFhat 0 (baseR 16).m 0 0 0 b 0 {0} * (baseW 16).m ^ 3 ∧
      cornerGate.deriv 0 b = 4 * coreFhat 0 (baseR 16).m 0 0 0 b 0 {1} ∧
      cornerGate.psi 0 b = (injectU (baseR 16) (some SigGate.id1)).psi 0 b +
        coreFhat 0 (baseR 16).m 0 0 0 b 0 {0} * ((baseW 16).psi0 C_REAL * (1 + (baseW 16).m + (baseW 16).m ^ 2)) := by
    intro b hb
    have hb1 := abs_lt_one_of_B hb
    have hW3_0 := W3.toMarked_spec (by norm_num : |(0 : ℝ)| < 1) b
    rw [mul_zero, W3.opt_eq_zero] at hW3_0
    have hch := chainMarked_spec (injectU (baseR 16) (some SigGate.id1)) W3.toMarked
      (by norm_num : |(0 : ℝ)| < 1) hb1 (by rw [hW3_0.1]; norm_num)
    have hinj := injectU_spec (baseR 16) (some SigGate.id1) (by norm_num : |(0 : ℝ)| < 1) hb1
      (fun Y hY => by cases hY; rw [(SigGate.id1_spec hb1).1]; exact hb1)
    have hid := SigGate.id1_spec hb1
    simp only [Option.getD_some, hid.1, hid.2.1, hid.2.2, mul_one, mul_zero, add_zero] at hinj
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (chainMarked _ _).mean 0 b = _; rw [hch.1, hW3_0.1, hinj.1]
    · change (chainMarked _ _).mark 0 b = _; rw [hch.2.1, hW3_0.1, hinj.2.1, hW3_0.2.1, hW3m]
    · change (chainMarked _ _).deriv 0 b = _; rw [hch.2.2.1, hW3_0.1, hW3_0.2.2.1, mul_zero, zero_add, hinj.2.2.2.2.1]
    · change (chainMarked _ _).psi 0 b = _; rw [hch.2.2.2, hW3_0.1, hinj.2.1, hW3_0.2.2.2]
      change _ + _ * W3.psi0 C_REAL = _; rw [hW3p]
  have hp16 := hAb.2.1; have hp16_2 := iMem_sq hp16; have hp16_3 := iMem_mul hp16_2 hp16
  let s0_i := simpleV0 ln2 iv lgB Ab jZero jVar
  have hp0_mc : JMemC ((57 + (baseR 16).m) / 256) s0_i.2.1
      (fun b => coreFhat 0 (baseR 16).m 0 0 0 b 0 {0}) :=
    coreD4LD_p0_0var_memC hAb.1
  have hmark_mc : JMemC (baseR 17).m
      (jMulK s0_i.2.1 (iMul (iSq Ab.2.1) Ab.2.1))
      (fun b => cornerGate.mark 0 b) := by
    have hm := jMemC_mulK hp0_mc hp16_3
    have hc : (57 + (baseR 16).m) / 256 * ((baseW 16).m ^ 2 * (baseW 16).m) = (baseR 17).m := by
      rw [(baseR_succ_spec C_REAL 16).1]
      have hw : (baseW 16).m = (57 + (baseR 16).m) / 256 := ((baseR 16).agWrap_spec C_REAL).1
      rw [hw]; ring
    rw [hc] at hm
    exact jMemC_congr hm (fun b hb => by rw [(hcg_spec b hb).2.1]; ring)
  have hpsiB_ge : JGe (jAdd s0_i.2.2.2.2.1
      (jMulK s0_i.2.1 (iMul Ab.2.2.2.1 (iAdd (iAdd iOne Ab.2.1) (iSq Ab.2.1)))))
      (fun b => cornerGate.psi 0 b) := by
    have h2 := jMem_mulK hp0 (iMem_mul hAb.2.2.2.1 (iMem_add (iMem_add iMem_one hp16) hp16_2))
    refine jGe_mono (jGe_add_mem hpsi0 h2) (fun b hb => le_of_eq ?_)
    have hinj := (injectU_spec (baseR 16) (some SigGate.id1) (by norm_num : |(0 : ℝ)| < 1) (abs_lt_one_of_B hb)
      (fun Y hY => by cases hY; rw [(SigGate.id1_spec (abs_lt_one_of_B hb)).1]; exact abs_lt_one_of_B hb)).2.2.2.2.2
    simp only [Option.getD_some, (SigGate.id1_spec (abs_lt_one_of_B hb)).1,
      (SigGate.id1_spec (abs_lt_one_of_B hb)).2.2, mul_zero, add_zero] at hinj
    rw [(hcg_spec b hb).2.2.2, hinj]; dsimp only; rw [mul_zero]
  refine ⟨⟨jMem_congr hzu (fun b hb => (hcg_spec b hb).1.symm),
    fun b hb => by rw [(hcg_spec b hb).1]; exact hzu1 b hb,
    jMemC_to_jMem hmark_mc, hpsiB_ge,
    jValMem_of_jMem (jMem_congr (jMem_mulI hp1 4) (fun b hb => by rw [(hcg_spec b hb).2.2.1]; push_cast; ring))⟩,
    jMemC_sub_center hmark_mc⟩

lemma checkEnv_sound {env : Env} (hok : checkEnv env = true) : ValidEnv env := by
  unfold checkEnv at hok; dsimp only at hok
  split at hok
  · rename_i hln2_pos
    simp only [decide_eq_true_eq] at hln2_pos
    simp only [Bool.and_eq_true] at hok
    have hln2 : IMem (lnUnit 2 1 34 1) (Real.log 2) := by
      simpa using iMem_lnUnit (a := 2) (b := 1) (by omega) (by omega) (by omega) tail34_ok
    have hiv : IMem (iInv (lnUnit 2 1 34 1)) (Real.log 2)⁻¹ := iMem_inv hln2 hln2_pos
    have hlgB : ∀ b, IMem B_INT b → IMem (logAtI (lnUnit 2 1 34 1) B_INT 34 1).1 (Real.log b / Real.log 2) :=
      fun b hb => (logAtI_sound hln2 tail34_ok hb hok.1.1.1.1.1.1.1.1.1.1).2
    have h0m : IMem iZero (baseR 0).m := by
      change IMem iZero SelfDualMarked.r0.m; rw [(SelfDualMarked.r0_spec C_REAL).1]; exact iMem_zero
    have h0f : IMem iZero ((baseR 0).psi0 C_REAL) := by
      change IMem iZero (SelfDualMarked.r0.psi0 C_REAL); rw [(SelfDualMarked.r0_spec C_REAL).2]; exact iMem_zero
    obtain ⟨hm16, hf16⟩ := baseRun_sound hln2 hiv 16 0 iZero iZero h0m h0f hok.1.1.1.1.1.1.1.1.1.2
    rw [Nat.zero_add] at hm16 hf16
    obtain ⟨hAb, hm17, hf17⟩ := baseStep_sound hln2 hiv hm16 hf16 hok.1.1.1.1.1.1.1.1.2
    obtain ⟨hFb, hm18, _⟩ := baseStep_sound hln2 hiv hm17 hf17 hok.1.1.1.1.1.1.1.2
    have hct18 := mkCtbl_sound hln2 hiv hm18 hok.1.1.1.1.1.1.2
    have hanc17 := mkAnchor_sound hln2 hiv tail34_ok hok.1.1.1.1.1.2
    have hanc18 := mkAnchor_sound hln2 hiv tail34_ok hok.1.1.1.1.2
    have heq16 := checkBaseEq4_sound hln2 hiv hAb.1 hok.1.1.2
    have heq17 := checkBaseEq4_sound hln2 hiv hFb.1 hok.1.2
    have hcg := mkCorner_ok hln2 hiv hlgB hAb heq16 hok.1.1.1.2
    rw [← beqEnv_eq hok.2]
    exact ⟨hln2, hiv, hlgB, hAb, heq16, hFb, heq17, hm18, hct18, hanc17, hFb.1, hanc18, hm18, hcg.1, hcg.2⟩
  · exact Bool.noConfusion hok

def armEdgeGate (F : SelfDualMarked) (B : MarkedSigGate) (i : Fin 9) : MarkedSigGate :=
  if isV i then B else F.toMarked

def armBaseGate (F : SelfDualMarked) (B : MarkedSigGate) : MarkedSigGate :=
  plugMarked (agMarked (armEdgeGate F B)) fun
    | Sum.inl i => if isV i.1 then SigGate.id0 else SigGate.id1
    | Sum.inr ⟨i, a⟩ => if a ∈ (armEdgeGate F B i).sig then SigGate.id1 else SigGate.id0

lemma card_V_9 : (Finset.univ.filter fun i : Fin 9 => isV i = true).card = 4 := by decide

lemma armBaseGate_spec (F : SelfDualMarked) (B : MarkedSigGate) {x0 b : ℝ}
    (hx0 : |x0| < 1) (hb : |b| < 1) :
    let x := bias3 x0 b 0
    let zB := B.mean 0 b; let aB := B.mark 0 b; let sh := aB - F.m
    (armBaseGate F B).mean x0 b = coreFhat 0 F.m zB sh x0 b 0 ∅ ∧
    (armBaseGate F B).mark x0 b = coreFhat 0 F.m zB sh x0 b 0 {0} ∧
    (armBaseGate F B).deriv x0 b = 4 * coreFhat 0 F.m zB sh x0 b 0 {1} + 4 * edgeQ x 4 * B.deriv 0 b ∧
    (armBaseGate F B).psi x0 b =
      psiCoreR (fun i => if isV i then zB else 0) (fun i => F.m + if isV i then sh else 0) x +
      edgeQ x 0 * privTerm C_REAL (F.m * x0) F.m (psiB C_REAL (Option.elim' x0 (fun _ : F.β => 0)) F.B) x0 (edgeEstar x 0) +
      4 * (edgeQ x 1 * privTerm C_REAL (F.m * b) F.m (psiB C_REAL (Option.elim' b (fun _ : F.β => 0)) F.B) b (edgeEstar x 1)) +
      4 * (edgeQ x 4 * privTerm C_REAL zB aB (B.psi 0 b) 0 (edgeEstar x 4)) := by
  intro x zB aB sh
  let E := armEdgeGate F B
  let G : (agMarked E).β → SigGate := fun
    | Sum.inl i => if isV i.1 then SigGate.id0 else SigGate.id1
    | Sum.inr ⟨i, a⟩ => if a ∈ (E i).sig then SigGate.id1 else SigGate.id0
  have h0s := SigGate.id0_spec b; have h1s := SigGate.id1_spec hb
  have hGvb : ValidBias (fun i => (G i).mean b) := fun i => by
    cases i with
    | inl i => dsimp only [G]; split_ifs <;> [simp [h0s.1]; simp [h1s.1, hb]]
    | inr p => dsimp only [G]; split_ifs <;> [simp [h1s.1, hb]; simp [h0s.1]]
  obtain ⟨hm, hmk, hd, hps⟩ := plugMarked_spec (agMarked E) G hx0 hb hGvb
  let u : Option ({i : Fin 9 // i ≠ 0} ⊕ (i : Fin 9) × (E i).β) → ℝ := Option.elim' x0 (fun i => (G i).mean b)
  let e := agMarkedEquiv (fun i => (E i).β)
  let yP : (i : Fin 9) × (E i).β → ℝ := fun p => sigBias (E p.1).sig b p.2
  have hu : u ∘ e = Sum.elim x yP := by
    funext z; cases z with
    | inl i =>
      change u (if h : i = 0 then none else some (Sum.inl ⟨i, h⟩)) = x i
      by_cases h : i = 0
      · subst h; simp [u, x, bias3]
      · simp only [h, ↓reduceDIte, u, Option.elim', G, x, bias3]
        cases isV i <;> simp [h0s.1, h1s.1]
    | inr p =>
      change u (some (Sum.inr p)) = yP p
      simp only [u, Option.elim', G, yP, sigBias]
      split_ifs <;> [exact h1s.1; exact h0s.1]
  have hvu : ValidBias u := validBias_elim_opt hx0 hGvb
  have hvb := validBias_bias3 hx0 hb (by norm_num : |(0 : ℝ)| < 1)
  have hvyP : ValidBias yP := fun p => validBias_sigBias (E p.1).sig hb p.2
  have hsp := agInject_spec C_REAL (β := fun i => (E i).β) hvb hvyP (fun i => (E i).hmono)
  dsimp only at hsp
  have hbi : ∀ i : Fin 9,
      pivB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn none = F.m + (if isV i then sh else 0) ∧
      expBoolB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn =
        (if isV i then zB else F.m * x i) := fun i => by
    cases hV : isV i
    · have hE : E i = F.toMarked := by simp [E, armEdgeGate, hV]
      have hts := F.toMarked_spec (hvb i) b
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨by change (E i).mark (x i) b = F.m; rw [hE, hts.2.1],
             by change (E i).mean (x i) b = F.m * x i; rw [hE, hts.1]⟩
    · have hE : E i = B := by simp [E, armEdgeGate, hV]
      have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hV
      have hxi : x i = 0 := by simp [x, bias3, hi0, hV]
      simp only [↓reduceIte, hxi]
      exact ⟨by change (E i).mark 0 b = F.m + sh; rw [hE]; change aB = F.m + sh; ring,
             by change (E i).mean 0 b = zB; rw [hE]⟩
  have ha_eq : (fun i => pivB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn none) =
      fun i => F.m + if isV i then sh else 0 := funext fun i => (hbi i).1
  have ht_eq : (fun i => expBoolB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn -
      pivB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn none * x i) =
      fun i => if isV i then zB else 0 := by
    funext i; rw [(hbi i).1, (hbi i).2]; cases hV : isV i
    · simp
    · have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hV
      simp [x, bias3, hi0, hV]
  rw [ht_eq, ha_eq] at hsp
  have hK : coreCond (fun i => if isV i then zB else 0) (fun i => F.m + if isV i then sh else 0) =
      coreCond (fun i => 0 + if isV i then zB else 0) (fun i => F.m + if isV i then sh else 0) := by simp
  have htr_m : expBoolB u (agMarked E).fn = expBoolB (Sum.elim x yP) (agInject fun i => (E i).fn) := by
    have h := expBoolB_transport e u (agInject fun i => (E i).fn); rw [hu] at h; exact h
  have htr_p : ∀ z : Fin 9 ⊕ (i : Fin 9) × (E i).β, pivB u (agMarked E).fn (e z) =
      pivB (Sum.elim x yP) (agInject fun i => (E i).fn) z := fun z => by
    have h := pivB_transport e hvu (agInject fun i => (E i).fn) z; rw [hu] at h; exact h
  have htr_s : psiB C_REAL u (agMarked E).fn =
      psiB C_REAL (Sum.elim x yP) (agInject fun i => (E i).fn) := by
    have h := psiB_transport C_REAL e u (agInject fun i => (E i).fn); rw [hu] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (plugMarked (agMarked E) G).mean x0 b = _
    rw [hm]; change expBoolB u (agMarked E).fn = _
    rw [htr_m, hsp.1, hK, ← coreFhat_empty_eq_expB 0 F.m zB sh hvb]
  · change (plugMarked (agMarked E) G).mark x0 b = _
    rw [hmk]; change pivB u (agMarked E).fn none = _
    have hp := htr_p (Sum.inl 0); change pivB u (agMarked E).fn none = _ at hp
    rw [hp, hsp.2.1 0, hK, ← coreFhat_single_eq 0 F.m zB sh hvb 0]
  · change (plugMarked (agMarked E) G).deriv x0 b = _
    rw [hd]; change ∑ i : (agMarked E).β, pivB u (agMarked E).fn (some i) * (G i).deriv b = _
    have hsplit : ∑ i : (agMarked E).β, pivB u (agMarked E).fn (some i) * (G i).deriv b =
        (∑ i : {i : Fin 9 // i ≠ 0}, pivB u (agMarked E).fn (some (Sum.inl i)) * (G (Sum.inl i)).deriv b) +
        (∑ p : (i : Fin 9) × (E i).β, pivB u (agMarked E).fn (some (Sum.inr p)) * (G (Sum.inr p)).deriv b) := by
      change ∑ i : {i : Fin 9 // i ≠ 0} ⊕ (i : Fin 9) × (E i).β, _ = _; exact Fintype.sum_sum_type _
    rw [hsplit]
    have hl : ∑ i : {i : Fin 9 // i ≠ 0}, pivB u (agMarked E).fn (some (Sum.inl i)) * (G (Sum.inl i)).deriv b =
        4 * coreFhat 0 F.m zB sh x0 b 0 {1} := by
      have ht : ∀ i : {i : Fin 9 // i ≠ 0},
          pivB u (agMarked E).fn (some (Sum.inl i)) * (G (Sum.inl i)).deriv b =
          if !isV i.1 then coreFhat 0 F.m zB sh x0 b 0 {1} else 0 := fun i => by
        cases hV : isV i.1
        · simp only [G, hV, Bool.false_eq_true, ↓reduceIte, Bool.not_false, h1s.2.1, mul_one]
          have hp := htr_p (Sum.inl i.1)
          change pivB u (agMarked E).fn (if h : i.1 = 0 then none else some (Sum.inl ⟨i.1, h⟩)) = _ at hp
          simp only [i.2, ↓reduceDIte] at hp
          rw [hp, hsp.2.1 i.1, hK, ← coreFhat_single_eq 0 F.m zB sh hvb i.1, coreFhat_d4_U _ _ _ _ _ _ _ i.2 hV]
        · simp [G, hV, h0s.2.1]
      rw [Finset.sum_congr rfl (fun i _ => ht i), ← Finset.sum_filter, Finset.sum_const, card_U_nz, nsmul_eq_mul]
      push_cast; rfl
    have hr : ∑ p : (i : Fin 9) × (E i).β, pivB u (agMarked E).fn (some (Sum.inr p)) * (G (Sum.inr p)).deriv b =
        4 * edgeQ x 4 * B.deriv 0 b := by
      rw [Fintype.sum_sigma]
      have hem : ∀ M : MarkedSigGate, M = F.toMarked → ∀ a : M.β, a ∉ M.sig := by
        rintro _ rfl a; exact Finset.notMem_empty a
      have hi : ∀ i : Fin 9, ∑ a : (E i).β, pivB u (agMarked E).fn (some (Sum.inr ⟨i, a⟩)) * (G (Sum.inr ⟨i, a⟩)).deriv b =
          if isV i = true then edgeQ x 4 * B.deriv 0 b else 0 := fun i => by
        cases hV : isV i
        · apply Finset.sum_eq_zero; intro a _
          have ha0 : a ∉ (E i).sig := hem (E i) (by simp [E, armEdgeGate, hV]) a
          simp [G, ha0, h0s.2.1]
        · simp only [↓reduceIte]
          have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hV
          have hxi : x i = 0 := by simp [x, bias3, hi0, hV]
          have hpt : ∀ a : (E i).β, pivB u (agMarked E).fn (some (Sum.inr ⟨i, a⟩)) * (G (Sum.inr ⟨i, a⟩)).deriv b =
              if a ∈ (E i).sig then edgeQ x 4 * pivB (Option.elim' 0 (sigBias (E i).sig b)) (E i).fn (some a) else 0 := fun a => by
            have hp := htr_p (Sum.inr ⟨i, a⟩); change pivB u (agMarked E).fn (some (Sum.inr ⟨i, a⟩)) = _ at hp
            have hxi' : bias3 x0 b 0 i = 0 := hxi
            rw [hp, hsp.2.2.1 i a, (edge_V_eq hV).1, hxi']
            dsimp only [G]; split_ifs <;> [simp [h1s.2.1, yP, x]; simp [h0s.2.1]]
          rw [Finset.sum_congr rfl (fun a _ => hpt a), ← Finset.sum_filter,
            show Finset.univ.filter (fun a : (E i).β => a ∈ (E i).sig) = (E i).sig by ext a; simp,
            ← Finset.mul_sum]
          congr 1; change (E i).deriv 0 b = B.deriv 0 b
          rw [show E i = B by simp [E, armEdgeGate, hV]]
      rw [Finset.sum_congr rfl (fun i _ => hi i), ← Finset.sum_filter, Finset.sum_const, card_V_9, nsmul_eq_mul]
      push_cast; ring
    rw [hl, hr]
  · change (plugMarked (agMarked E) G).psi x0 b = _
    have hz : ∑ i : (agMarked E).β, pivB u (agMarked E).fn (some i) * (G i).psi b = 0 := by
      apply Finset.sum_eq_zero; intro i _
      cases i <;> (dsimp only [G]; split_ifs <;> simp [h0s.2.2, h1s.2.2])
    rw [hps]; change psiB C_REAL u (agMarked E).fn + ∑ i : (agMarked E).β, pivB u (agMarked E).fn (some i) * (G i).psi b = _
    rw [hz, add_zero, htr_s, hsp.2.2.2]
    have hsum : ∑ i : Fin 9, edgeQ x i * privTerm C_REAL
        (expBoolB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn)
        (pivB (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn none)
        (psiB C_REAL (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn) (x i) (edgeEstar x i) =
      edgeQ x 0 * privTerm C_REAL (F.m * x0) F.m (psiB C_REAL (Option.elim' x0 (fun _ : F.β => 0)) F.B) x0 (edgeEstar x 0) +
      4 * (edgeQ x 1 * privTerm C_REAL (F.m * b) F.m (psiB C_REAL (Option.elim' b (fun _ : F.β => 0)) F.B) b (edgeEstar x 1)) +
      4 * (edgeQ x 4 * privTerm C_REAL zB aB (B.psi 0 b) 0 (edgeEstar x 4)) := by
      apply sum_fin9_split3
      · rw [(hbi 0).1, (hbi 0).2]
        have hV : isV 0 = false := by decide
        have hE : E 0 = F.toMarked := by simp [E, armEdgeGate, hV]
        have hx0' : x 0 = x0 := by simp [x, bias3]
        have hx0'' : bias3 x0 b 0 0 = x0 := hx0'
        have hps0 : (E 0).psi (x 0) b = psiB C_REAL (Option.elim' x0 (fun _ : F.β => 0)) F.B := by
          rw [hE, (F.toMarked_spec (hvb 0) b).2.2.2, hx0'']
        simp only [hV, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [show psiB C_REAL (Option.elim' (x 0) (fun a => yP ⟨0, a⟩)) (E 0).fn = _ from hps0, hx0']
      · intro i hi0 hiV; rw [(hbi i).1, (hbi i).2, (edge_U_eq hi0 hiV).1, (edge_U_eq hi0 hiV).2]
        have hE : E i = F.toMarked := by simp [E, armEdgeGate, hiV]
        have hxi : x i = b := by simp [x, bias3, hi0, hiV]
        have hxi' : bias3 x0 b 0 i = b := hxi
        have hpsi' : (E i).psi (x i) b = psiB C_REAL (Option.elim' b (fun _ : F.β => 0)) F.B := by
          rw [hE, (F.toMarked_spec (hvb i) b).2.2.2, hxi']
        simp only [hiV, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [show psiB C_REAL (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn = _ from hpsi', hxi]
      · intro i hiV; rw [(hbi i).1, (hbi i).2, (edge_V_eq hiV).1, (edge_V_eq hiV).2]
        have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hiV
        have hE : E i = B := by simp [E, armEdgeGate, hiV]
        have hxi : x i = 0 := by simp [x, bias3, hi0, hiV]
        have hpsi' : (E i).psi (x i) b = B.psi 0 b := by rw [hE, hxi]
        simp only [hiV, ↓reduceIte, show F.m + sh = aB by ring]
        rw [show psiB C_REAL (Option.elim' (x i) (fun a => yP ⟨i, a⟩)) (E i).fn = _ from hpsi', hxi]
    rw [hsum]; unfold psiCoreR; dsimp only; ring


def ValidState (st : State) : Prop :=
  ∃ G : SigGate,
    JMem st.1 G.mean ∧
    (∀ b, IMem B_INT b → |G.mean b| < 1) ∧
    (∀ b, IMem B_INT b → IMem st.2.1 (G.deriv b)) ∧
    JGe st.2.2 G.psi

def ValidOptState : Option State → Prop
  | none => True
  | some s => ValidState s

lemma validState_zero : ValidState (jZero, iZero, jZero) :=
  ⟨SigGate.id0,
   jMem_congr jMem_zero (fun b _ => (SigGate.id0_spec b).1.symm),
   fun b _ => by simp [(SigGate.id0_spec b).1],
   fun b _ => by rw [(SigGate.id0_spec b).2.1]; exact iMem_zero,
   jGe_mono jGe_zero (fun b _ => le_of_eq (SigGate.id0_spec b).2.2.symm)⟩

private lemma armExtStep_sound {ln2 iv lgB : I} {Fb : BaseData}
    {uj markj psij duj : J} {x : ℝ → ℝ} {M : MarkedSigGate} {y : Option State}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hFb : BaseOk 17 Fb) (heq17 : BaseEq4Ok (baseR 17))
    (hx1 : ∀ b, IMem B_INT b → |x b| < 1)
    (hM : MarkedOk x uj markj psij duj M) (hy : ValidOptState y)
    (hok : (armExtStep ln2 iv lgB Fb uj markj psij duj y).2.2.2.2 = true) :
    let r := armExtStep ln2 iv lgB Fb uj markj psij duj y
    ∃ M' : MarkedSigGate, MarkedOk x r.1 r.2.1 r.2.2.1 r.2.2.2.1 M' := by
  intro r
  cases y with
  | none =>
    dsimp only [r]; unfold armExtStep at hok ⊢; dsimp only at hok ⊢
    obtain ⟨_, hu1, hu, hp0, _, hpsi0⟩ := simpleV0_sound hln2 hiv hlgB hFb heq17 hM.1 jMem_zero hok
    refine ⟨chainMarked (injectU (baseR 17) none) M, ?_⟩
    have hsp : ∀ b, IMem B_INT b →
        let ub := M.mean (x b) b
        (chainMarked (injectU (baseR 17) none) M).mean (x b) b = coreFhat 0 (baseR 17).m 0 0 ub 0 0 ∅ ∧
        (chainMarked (injectU (baseR 17) none) M).mark (x b) b = coreFhat 0 (baseR 17).m 0 0 ub 0 0 {0} * M.mark (x b) b ∧
        0 ≤ coreFhat 0 (baseR 17).m 0 0 ub 0 0 {0} ∧
        (chainMarked (injectU (baseR 17) none) M).deriv (x b) b = coreFhat 0 (baseR 17).m 0 0 ub 0 0 {0} * M.deriv (x b) b ∧
        (chainMarked (injectU (baseR 17) none) M).psi (x b) b =
          (injectU (baseR 17) none).psi ub b + coreFhat 0 (baseR 17).m 0 0 ub 0 0 {0} * M.psi (x b) b := by
      intro b hb ub
      have hch := chainMarked_spec (injectU (baseR 17) none) M (hx1 b hb) (abs_lt_one_of_B hb) (hM.2.1 b hb)
      have hinj := injectU_spec (baseR 17) none (hM.2.1 b hb) (abs_lt_one_of_B hb) (fun _ h => by cases h)
      simp only [Option.getD_none, (SigGate.id0_spec b).1, (SigGate.id0_spec b).2.1, mul_zero] at hinj
      exact ⟨hch.1.trans hinj.1, by rw [hch.2.1, hinj.2.1], hinj.2.1 ▸ hinj.2.2.1,
        by rw [hch.2.2.1, hinj.2.1, hinj.2.2.2.2.1, add_zero], by rw [hch.2.2.2, hinj.2.1]⟩
    refine ⟨jMem_congr hu (fun b hb => (hsp b hb).1.symm),
      fun b hb => by rw [(hsp b hb).1]; exact hu1 b hb,
      jMem_congr (jMem_mul hp0 hM.2.2.1) (fun b hb => (hsp b hb).2.1.symm), ?_,
      jValMem_congr (jValMem_mul (jValMem_of_jMem hp0) hM.2.2.2.2) (fun b hb => (hsp b hb).2.2.2.1.symm)⟩
    refine jGe_mono (jGe_add hpsi0 (jGe_mul_nonneg hp0 (fun b hb => (hsp b hb).2.2.1) hM.2.2.2.1))
      (fun b hb => le_of_eq ?_)
    have hinj := (injectU_spec (baseR 17) none (hM.2.1 b hb) (abs_lt_one_of_B hb) (fun _ h => by cases h)).2.2.2.2.2
    simp only [Option.getD_none, (SigGate.id0_spec b).1, (SigGate.id0_spec b).2.2, mul_zero, add_zero] at hinj
    rw [(hsp b hb).2.2.2.2, hinj]; simp only [mul_zero]
  | some st =>
    obtain ⟨Y, hYm, hY1, hYd, hYp⟩ := hy
    dsimp only [r]; unfold armExtStep at hok ⊢; dsimp only at hok ⊢
    obtain ⟨_, hu1, hu, hp0, hp1, hpsi0⟩ := simpleV0_sound hln2 hiv hlgB hFb heq17 hM.1 hYm hok
    refine ⟨chainMarked (injectU (baseR 17) (some Y)) M, ?_⟩
    have hsp : ∀ b, IMem B_INT b →
        let ub := M.mean (x b) b
        (chainMarked (injectU (baseR 17) (some Y)) M).mean (x b) b = coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 ∅ ∧
        (chainMarked (injectU (baseR 17) (some Y)) M).mark (x b) b = coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 {0} * M.mark (x b) b ∧
        0 ≤ coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 {0} ∧
        0 ≤ coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 {1} ∧
        (chainMarked (injectU (baseR 17) (some Y)) M).deriv (x b) b =
          coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 {0} * M.deriv (x b) b +
          4 * coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 {1} * Y.deriv b ∧
        (chainMarked (injectU (baseR 17) (some Y)) M).psi (x b) b =
          (injectU (baseR 17) (some Y)).psi ub b +
          coreFhat 0 (baseR 17).m 0 0 ub (Y.mean b) 0 {0} * M.psi (x b) b := by
      intro b hb ub
      have hch := chainMarked_spec (injectU (baseR 17) (some Y)) M (hx1 b hb) (abs_lt_one_of_B hb) (hM.2.1 b hb)
      have hinj := injectU_spec (baseR 17) (some Y) (hM.2.1 b hb) (abs_lt_one_of_B hb)
        (fun Y' h => by cases h; exact hY1 b hb)
      simp only [Option.getD_some] at hinj
      exact ⟨hch.1.trans hinj.1, by rw [hch.2.1, hinj.2.1], hinj.2.1 ▸ hinj.2.2.1, hinj.2.2.2.1,
        by rw [hch.2.2.1, hinj.2.1, hinj.2.2.2.2.1], by rw [hch.2.2.2, hinj.2.1]⟩
    have ht4 := jMem_mulI hp1 4
    have hdu_ext : JValMem (jMulK (jMulI (simpleV0 ln2 iv lgB Fb uj st.1).2.2.1 4) st.2.1)
        (fun b => 4 * coreFhat 0 (baseR 17).m 0 0 (M.mean (x b) b) (Y.mean b) 0 {1} * Y.deriv b) :=
      jValMem_congr (jValMem_mulK_pt (jValMem_of_jMem ht4) hYd) (fun b _ => by push_cast; ring)
    refine ⟨jMem_congr hu (fun b hb => (hsp b hb).1.symm),
      fun b hb => by rw [(hsp b hb).1]; exact hu1 b hb,
      jMem_congr (jMem_mul hp0 hM.2.2.1) (fun b hb => (hsp b hb).2.1.symm), ?_, ?_⟩
    · have ht4_nn : ∀ b, IMem B_INT b → 0 ≤ coreFhat 0 (baseR 17).m 0 0 (M.mean (x b) b) (Y.mean b) 0 {1} * ((4 : Int) : ℝ) :=
        fun b hb => by push_cast; linarith [(hsp b hb).2.2.2.1]
      refine jGe_mono (jGe_add (jGe_add hpsi0 (jGe_mul_nonneg hp0 (fun b hb => (hsp b hb).2.2.1) hM.2.2.2.1))
        (jGe_mul_nonneg ht4 ht4_nn hYp)) (fun b hb => le_of_eq ?_)
      have hinj := (injectU_spec (baseR 17) (some Y) (hM.2.1 b hb) (abs_lt_one_of_B hb)
        (fun Y' h => by cases h; exact hY1 b hb)).2.2.2.2.2
      simp only [Option.getD_some] at hinj
      rw [(hsp b hb).2.2.2.2.2, hinj]; push_cast; ring
    · exact jValMem_congr (jValMem_add (jValMem_mul (jValMem_of_jMem hp0) hM.2.2.2.2) hdu_ext)
        (fun b hb => (hsp b hb).2.2.2.2.1.symm)

private lemma armStep_sound {env : Env} {xj : J} {x : ℝ → ℝ} {e0 e1 e2 : Option State}
    (henv : ValidEnv env) (hx : JMem xj x)
    (he0 : ValidOptState e0) (he1 : ValidOptState e1) (he2 : ValidOptState e2)
    (hok : (armStep env xj e0 e1 e2).2.2.2.2 = true) :
    let r := armStep env xj e0 e1 e2
    ∃ M : MarkedSigGate, MarkedOk x r.1 r.2.1 r.2.2.1 r.2.2.2.1 M := by
  intro r
  obtain ⟨hln2, hiv, hlgB, _, _, hFb, heq17, _, _, hanc17, hm17_anc, _, _, hB, hshB⟩ := henv
  dsimp only [r]; unfold armStep at hok ⊢; dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hbdx, hu1, hu, hp0, hp1, _, hpsi_c⟩ :=
    coreD4Arm_sound hln2 hiv hlgB hFb.2.2.2.2.2 hFb.1 hB.1 hshB hx jMem_var
      hok.1.1.1.1.1.1.1.1.1
  have hx1 : ∀ b, IMem B_INT b → |x b| < 1 := fun b hb => (hbdx b hb).1
  obtain ⟨_, hQ0, hE0⟩ := edge0_sound hiv jMem_var jMem_zero hok.1.1.1.1.1.1.1.1.2 x hx1
  obtain ⟨_, hQ1, hE1⟩ := edge1_sound hiv hx jMem_var jMem_zero hok.1.1.1.1.1.1.1.2
  obtain ⟨_, hQ4, hE4⟩ := edge4_sound hiv hx jMem_var jMem_zero hok.1.1.1.1.1.1.2
  obtain ⟨_, hpl0⟩ := plainStep_sound hFb heq17 hx hE0 hok.1.1.1.1.1.2
  obtain ⟨_, hpl1⟩ := plainStep_sound hFb heq17 jMem_var hE1 hok.1.1.1.1.2
  have hpr4 := privStep_sound hiv hanc17 (iMem_le_bounds hm17_anc) hB.1 hB.2.2.1 hB.2.2.2.1
    jMem_zero hE4 hok.1.1.1.2
  have hQpos : ∀ i : Fin 9, ∀ b, IMem B_INT b → 0 ≤ edgeQ (bias3 (x b) b 0) i := fun i b hb =>
    (edgeQ_pos (validBias_bias3 (hx1 b hb) (abs_lt_one_of_B hb) (by norm_num)) i).le
  have hsp := fun b (hb : IMem B_INT b) =>
    armBaseGate_spec (baseR 17) cornerGate (hx1 b hb) (abs_lt_one_of_B hb)
  have hM0_m := jMem_congr hu (fun b hb => (hsp b hb).1.symm)
  have hM0_k := jMem_congr hp0 (fun b hb => (hsp b hb).2.1.symm)
  have ht0 := jGe_mul_nonneg hQ0 (hQpos 0) hpl0
  have ht1 := jGe_mulI_nonneg (jGe_mul_nonneg hQ1 (hQpos 1) hpl1) (by omega : (0 : Int) ≤ 4)
  have ht4 := jGe_mulI_nonneg (jGe_mul_nonneg hQ4 (hQpos 4) hpr4) (by omega : (0 : Int) ≤ 4)
  have hM0_p := jGe_mono (jGe_add (jGe_add (jGe_mem_add hpsi_c ht0) ht1) ht4) (fun b hb =>
    show _ ≤ (armBaseGate (baseR 17) cornerGate).psi (x b) b from le_of_eq (by
      rw [(hsp b hb).2.2.2]; dsimp only; push_cast; ring))
  have hd1 := jValMem_of_jMem (jMem_mulI hp1 4)
  have hd2 := jValMem_mulI (jValMem_mul (jValMem_of_jMem hQ4) hB.2.2.2.2) 4
  have hM0_d := jValMem_congr (jValMem_add hd1 hd2) (fun b hb =>
    show _ = (armBaseGate (baseR 17) cornerGate).deriv (x b) b from by
      rw [(hsp b hb).2.2.1]; dsimp only; push_cast; ring)
  obtain ⟨M1, hM1⟩ := armExtStep_sound hln2 hiv hlgB hFb heq17 hx1
    ⟨hM0_m, fun b hb => by rw [(hsp b hb).1]; exact hu1 b hb, hM0_k, hM0_p, hM0_d⟩ he0 hok.1.1.2
  obtain ⟨M2, hM2⟩ := armExtStep_sound hln2 hiv hlgB hFb heq17 hx1 hM1 he1 hok.1.2
  exact armExtStep_sound hln2 hiv hlgB hFb heq17 hx1 hM2 he2 hok.2

def jointGate (prev : SigGate) (M : MarkedSigGate) : SigGate :=
  plugMany (agInject (fun _ : Fin 9 => M.fn)) (agInject_mono fun _ => M.hmono) fun
    | Sum.inl _ => prev
    | Sum.inr ⟨_, a⟩ => if a ∈ M.sig then SigGate.id1 else SigGate.id0

lemma jointGate_spec (prev : SigGate) (M : MarkedSigGate) {b : ℝ}
    (hb : |b| < 1) (hx : |prev.mean b| < 1) :
    let x := prev.mean b; let z := M.mean x b; let a := M.mark x b; let t := z - a * x
    (jointGate prev M).mean b = coreFhat t a 0 0 x x x ∅ ∧
    0 ≤ coreFhat t a 0 0 x x x {0} ∧
    (jointGate prev M).deriv b =
      9 * coreFhat t a 0 0 x x x {0} * prev.deriv b +
      9 * edgeQ (fun _ => x) 0 * M.deriv x b ∧
    (jointGate prev M).psi b =
      psiCoreR (fun _ => t) (fun _ => a) (fun _ => x) +
      9 * edgeQ (fun _ => x) 0 * privTerm C_REAL z a (M.psi x b) x (edgeEstar (fun _ => x) 0) +
      9 * coreFhat t a 0 0 x x x {0} * prev.psi b := by
  intro x z a t
  let G : Fin 9 ⊕ (i : Fin 9) × M.β → SigGate := fun
    | Sum.inl _ => prev
    | Sum.inr ⟨_, s⟩ => if s ∈ M.sig then SigGate.id1 else SigGate.id0
  have h0s := SigGate.id0_spec b; have h1s := SigGate.id1_spec hb
  let yP : (i : Fin 9) × M.β → ℝ := fun p => sigBias M.sig b p.2
  have hGvb : ValidBias (fun w => (G w).mean b) := fun w => by
    cases w with
    | inl _ => exact hx
    | inr p => dsimp only [G]; split_ifs <;> [simp [h1s.1, hb]; simp [h0s.1]]
  have hGe : (fun w => (G w).mean b) = Sum.elim (fun _ : Fin 9 => x) yP := by
    funext w; cases w with
    | inl _ => rfl
    | inr p => simp only [G, Sum.elim_inr, yP, sigBias]; split_ifs <;> [exact h1s.1; exact h0s.1]
  obtain ⟨hm, hd, hps⟩ := plugMany_spec (agInject_mono fun _ : Fin 9 => M.hmono) G hb hGvb
  rw [hGe] at hm hd hps
  have hvb : ValidBias (fun _ : Fin 9 => x) := fun _ => hx
  have hvb3 : ValidBias (bias3 x x x) := validBias_bias3 hx hx hx
  have hbx : (fun _ : Fin 9 => x) = bias3 x x x := by funext i; simp [bias3]
  have hvyP : ValidBias yP := fun p => validBias_sigBias M.sig hb p.2
  have hsp := agInject_spec C_REAL (β := fun _ : Fin 9 => M.β) hvb hvyP (fun _ => M.hmono)
  dsimp only at hsp
  have hta : (fun i : Fin 9 => expBoolB (Option.elim' x (fun s => yP ⟨i, s⟩)) M.fn -
      pivB (Option.elim' x (fun s => yP ⟨i, s⟩)) M.fn none * x) = fun _ => t := rfl
  have hae : (fun i : Fin 9 => pivB (Option.elim' x (fun s => yP ⟨i, s⟩)) M.fn none) = fun _ => a := rfl
  rw [hta, hae] at hsp
  have hK : coreCond (fun _ : Fin 9 => t) (fun _ : Fin 9 => a) =
      coreCond (fun i => t + if isV i then (0 : ℝ) else 0) (fun i => a + if isV i then (0 : ℝ) else 0) := by simp
  have hp_eq : ∀ i : Fin 9, pivB (Sum.elim (fun _ : Fin 9 => x) yP) (agInject fun _ => M.fn) (Sum.inl i) =
      coreFhat t a 0 0 x x x {0} := fun i => by
    have hs := coreFhat_single_eq t a 0 0 hvb3 i
    rw [show bias3 x x x i = x by simp [bias3]] at hs
    rw [hsp.2.1 i, hbx, hK, ← hs, coreFhat_g72_singleton]
  have hp_nn : 0 ≤ coreFhat t a 0 0 x x x {0} := by
    rw [← hp_eq 0]; exact pivB_nonneg (validBias_elim_sum hvb hvyP) (agInject_mono fun _ => M.hmono) (Sum.inl 0)
  have hsum_L : ∀ (v : SigGate → ℝ), v SigGate.id0 = 0 →
      ∑ i : Fin 9, pivB (Sum.elim (fun _ => x) yP) (agInject fun _ => M.fn) (Sum.inl i) * v (G (Sum.inl i)) =
      9 * coreFhat t a 0 0 x x x {0} * v prev := fun v _ => by
    have hG0 : ∀ i : Fin 9, G (Sum.inl i) = prev := fun _ => rfl
    rw [Finset.sum_congr rfl (fun i _ => by rw [hp_eq i, hG0 i]), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  refine ⟨?_, hp_nn, ?_, ?_⟩
  · change (plugMany _ _ G).mean b = _; rw [hm, hsp.1, hbx, hK, ← coreFhat_empty_eq_expB t a 0 0 hvb3]
  · change (plugMany _ _ G).deriv b = _; rw [hd, Fintype.sum_sum_type, hsum_L (fun g => g.deriv b) h0s.2.1]
    congr 1; rw [Fintype.sum_sigma]
    have hi : ∀ i : Fin 9, ∑ s : M.β, pivB (Sum.elim (fun _ => x) yP) (agInject fun _ => M.fn) (Sum.inr ⟨i, s⟩) *
        (G (Sum.inr ⟨i, s⟩)).deriv b = edgeQ (fun _ => x) 0 * M.deriv x b := fun i => by
      have hpt : ∀ s : M.β, pivB (Sum.elim (fun _ => x) yP) (agInject fun _ => M.fn) (Sum.inr ⟨i, s⟩) *
          (G (Sum.inr ⟨i, s⟩)).deriv b =
          if s ∈ M.sig then edgeQ (fun _ => x) 0 * pivB (Option.elim' x (sigBias M.sig b)) M.fn (some s) else 0 := fun s => by
        rw [hsp.2.2.1 i s, (edge_const_eq i).1]; dsimp only [G, yP]; split_ifs <;> [simp [h1s.2.1]; simp [h0s.2.1]]
      rw [Finset.sum_congr rfl (fun s _ => hpt s), ← Finset.sum_filter,
        show Finset.univ.filter (fun s : M.β => s ∈ M.sig) = M.sig by ext s; simp, ← Finset.mul_sum]; rfl
    rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; push_cast; ring
  · change (plugMany _ _ G).psi b = _; rw [hps, Fintype.sum_sum_type, hsum_L (fun g => g.psi b) h0s.2.2]
    have hr0 : ∑ p : (i : Fin 9) × M.β, pivB (Sum.elim (fun _ => x) yP) (agInject fun _ => M.fn) (Sum.inr p) *
        (G (Sum.inr p)).psi b = 0 := Finset.sum_eq_zero fun p _ => by
      dsimp only [G]; split_ifs <;> simp [h1s.2.2, h0s.2.2]
    rw [hr0, add_zero, hsp.2.2.2]
    have hpv : ∑ i : Fin 9, edgeQ (fun _ => x) i * privTerm C_REAL z a (M.psi x b) x (edgeEstar (fun _ => x) i) =
        9 * edgeQ (fun _ => x) 0 * privTerm C_REAL z a (M.psi x b) x (edgeEstar (fun _ => x) 0) := by
      rw [Finset.sum_congr rfl (fun i _ => by rw [(edge_const_eq i).1, (edge_const_eq i).2]),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    change _ + ∑ i : Fin 9, edgeQ (fun _ => x) i * privTerm C_REAL z a (M.psi x b) x (edgeEstar (fun _ => x) i) + _ = _
    rw [hpv]; unfold psiCoreR; dsimp only

private lemma stateSub_sound {a b : State} {G : SigGate} (h : stateSub a b = true)
    (hm : JMem a.1 G.mean) (h1 : ∀ x, IMem B_INT x → |G.mean x| < 1)
    (hd : ∀ x, IMem B_INT x → IMem a.2.1 (G.deriv x)) (hp : JGe a.2.2 G.psi) : ValidState b := by
  unfold stateSub at h; simp only [Bool.and_eq_true] at h
  exact ⟨G, jMem_sub h.1.1 hm, h1, fun x hx => iSub_sound h.1.2 (hd x hx), jGe_sub h.2 hp⟩

lemma validState_joint {env : Env} {prev out : State} {e0 e1 e2 : Option State}
    (henv : ValidEnv env) (hprev : ValidState prev)
    (he0 : ValidOptState e0) (he1 : ValidOptState e1) (he2 : ValidOptState e2)
    (hok : checkJoint env prev e0 e1 e2 out = true) : ValidState out := by
  unfold checkJoint at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨hr_ok, hsub⟩ := hok
  obtain ⟨P, hPm, hP1, hPd, hPp⟩ := hprev
  unfold jointStep at hr_ok; dsimp only at hr_ok
  simp only [Bool.and_eq_true] at hr_ok
  obtain ⟨M, hM⟩ := armStep_sound henv hPm he0 he1 he2 hr_ok.1.1.1
  obtain ⟨hln2, hiv, hlgB, _, _, _, _, _, hct18, _, _, hanc18, hm18_anc, _, _⟩ := henv
  have ht := jMem_sub' hM.1 (jMem_mul hPm hM.2.2.1)
  obtain ⟨_, hu1, hu, hp, hpsi_c⟩ := coreG72LED_sound hln2 hiv hlgB hct18
    (jMem_congr ht (fun b _ => show _ = M.mean (P.mean b) b - M.mark (P.mean b) b * P.mean b by ring)) hM.2.2.1 hPm hr_ok.1.1.2
  obtain ⟨_, hQ0, hE0⟩ := edge0_sound hiv hPm hPm hr_ok.1.2 P.mean hP1
  have hpr := privStep_sound hiv hanc18 (iMem_le_bounds hm18_anc) hM.1 hM.2.2.1 hM.2.2.2.1 hPm hE0 hr_ok.2
  have hsp := fun b (hb : IMem B_INT b) => jointGate_spec P M (abs_lt_one_of_B hb) (hP1 b hb)
  have hbx : ∀ b, bias3 (P.mean b) (P.mean b) (P.mean b) = fun _ => P.mean b := fun b => by funext i; simp [bias3]
  have hQpos : ∀ b, IMem B_INT b → 0 ≤ edgeQ (bias3 (P.mean b) (P.mean b) (P.mean b)) 0 := fun b hb =>
    (edgeQ_pos (validBias_bias3 (hP1 b hb) (hP1 b hb) (hP1 b hb)) 0).le
  refine stateSub_sound (G := jointGate P M) hsub ?_ ?_ ?_ ?_
  · exact jMem_congr hu (fun b hb => (hsp b hb).1.symm)
  · intro b hb; rw [(hsp b hb).1]; exact hu1 b hb
  · intro b hb
    have h1 := iMem_mul (jVal_mem (jMem_mulI hp 9) hb) (hPd b hb)
    have h2 := iMem_mulI (iMem_mul (jVal_mem hQ0 hb) (jValMem_eval hM.2.2.2.2 hb)) 9
    have h12 := iMem_add h1 h2
    rw [(hsp b hb).2.2.1, show 9 * _ * P.deriv b + 9 * edgeQ (fun _ => P.mean b) 0 * M.deriv (P.mean b) b =
      coreFhat (M.mean (P.mean b) b - M.mark (P.mean b) b * P.mean b) (M.mark (P.mean b) b) 0 0 (P.mean b) (P.mean b) (P.mean b) {0} * ((9 : Int) : ℝ) * P.deriv b +
      edgeQ (bias3 (P.mean b) (P.mean b) (P.mean b)) 0 * M.deriv (P.mean b) b * ((9 : Int) : ℝ) by rw [hbx b]; push_cast; ring]
    exact h12
  · have htot := jMem_mulI hp 9
    have htot_nn : ∀ b, IMem B_INT b → 0 ≤ coreFhat (M.mean (P.mean b) b - M.mark (P.mean b) b * P.mean b)
        (M.mark (P.mean b) b) 0 0 (P.mean b) (P.mean b) (P.mean b) {0} * ((9 : Int) : ℝ) := fun b hb => by
      have hs := (hsp b hb).2.1; push_cast; linarith only [hs]
    have h9pr := jGe_mulI_nonneg (jGe_mul_nonneg hQ0 hQpos hpr) (by omega : (0 : Int) ≤ 9)
    have h9p := jGe_mul_nonneg htot htot_nn hPp
    refine jGe_mono (jGe_mem_add hpsi_c (jGe_add h9pr h9p)) (fun b hb => le_of_eq ?_)
    rw [(hsp b hb).2.2.2, hbx b]; push_cast; ring

lemma validState_expand9 {env : Env} {prev out : State}
    (henv : ValidEnv env) (hprev : ValidState prev)
    (hok : checkExpand9 env prev out = true) : ValidState out := by
  unfold checkExpand9 at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨hr_ok, hsub⟩ := hok
  obtain ⟨P, hPm, hP1, hPd, hPp⟩ := hprev
  unfold expand9Step at hr_ok; dsimp only at hr_ok
  simp only [Bool.and_eq_true] at hr_ok
  obtain ⟨hln2, hiv, hlgB, hAb, heq16, _, _, _, _, _, _, _, _, _, _⟩ := henv
  obtain ⟨_, hu1, hu, hp, hpsi_c⟩ := coreG72LD_sound hln2 hiv hlgB hAb.2.2.2.2.2 hAb.1 hPm hr_ok.1.1
  obtain ⟨_, hQ0, hE0⟩ := edge0_sound hiv hPm hPm hr_ok.1.2 P.mean hP1
  obtain ⟨_, hpl⟩ := plainStep_sound hAb heq16 hPm hE0 hr_ok.2
  let M := (baseR 16).toMarked
  have hM_spec := fun b (hb : IMem B_INT b) => (baseR 16).toMarked_spec (hP1 b hb) b
  have hsp := fun b (hb : IMem B_INT b) => jointGate_spec P M (abs_lt_one_of_B hb) (hP1 b hb)
  have hbx : ∀ b, bias3 (P.mean b) (P.mean b) (P.mean b) = fun _ => P.mean b := fun b => by funext i; simp [bias3]
  have hQpos : ∀ b, IMem B_INT b → 0 ≤ edgeQ (bias3 (P.mean b) (P.mean b) (P.mean b)) 0 := fun b hb =>
    (edgeQ_pos (validBias_bias3 (hP1 b hb) (hP1 b hb) (hP1 b hb)) 0).le
  refine stateSub_sound (G := jointGate P M) hsub ?_ ?_ ?_ ?_
  · exact jMem_congr hu (fun b hb => by
      have hs := (hsp b hb).1; have hm := hM_spec b hb
      rw [hs, hm.1, hm.2.1, sub_self])
  · intro b hb; have hs := (hsp b hb).1; have hm := hM_spec b hb
    rw [hs, hm.1, hm.2.1, sub_self]; exact hu1 b hb
  · intro b hb
    have h1 := iMem_mul (jVal_mem (jMem_mulI hp 9) hb) (hPd b hb)
    have hs := (hsp b hb).2.2.1; have hm := hM_spec b hb
    rw [hs, hm.1, hm.2.1, hm.2.2.1, sub_self, mul_zero, add_zero,
      show 9 * coreFhat 0 (baseR 16).m 0 0 (P.mean b) (P.mean b) (P.mean b) {0} * P.deriv b =
        coreFhat 0 (baseR 16).m 0 0 (P.mean b) (P.mean b) (P.mean b) {0} * ((9 : Int) : ℝ) * P.deriv b by push_cast; ring]
    exact h1
  · have htot := jMem_mulI hp 9
    have htot_nn : ∀ b, IMem B_INT b → 0 ≤ coreFhat 0 (baseR 16).m 0 0 (P.mean b) (P.mean b) (P.mean b) {0} * ((9 : Int) : ℝ) := fun b hb => by
      have hs := (hsp b hb).2.1; have hm := hM_spec b hb
      rw [hm.1, hm.2.1, sub_self] at hs; push_cast; linarith only [hs]
    refine jGe_mono (jGe_mem_add hpsi_c (jGe_add (jGe_mulI_nonneg (jGe_mul_nonneg hQ0 hQpos hpl) (by omega : (0 : Int) ≤ 9))
      (jGe_mul_nonneg htot htot_nn hPp))) (fun b hb => le_of_eq ?_)
    have hs := (hsp b hb).2.2.2; have hm := hM_spec b hb
    rw [hs, hm.1, hm.2.1, hm.2.2.2, sub_self, hbx b]; push_cast; ring

lemma checkBranch_sound {st : State} {loI hiI : I} {loR hiR : ℝ}
    (hst : ValidState st) (hlo : IMem loI loR) (hhi : IMem hiI hiR)
    (hB1 : B_LO_R ≤ loR) (hB2 : hiR ≤ B_HI_R)
    (hok : checkBranch st loI hiI = true) :
    ∀ H : MonGate, loR ≤ H.mean0 → H.mean0 ≤ hiR → H.psi0 ≤ 0 →
      ∃ H' : MonGate, B_LO_R ≤ H'.mean0 ∧ H'.mean0 ≤ B_HI_R ∧ H.lyap + DRIFT_R / 2 ≤ H'.lyap := by
  intro H hb1 hb2 hHp
  obtain ⟨S, hSm, _, hSd, hSp⟩ := hst
  unfold checkBranch at hok; dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  set b := H.mean0
  have hbB : IMem B_INT b := iMem_B_of_Icc (hB1.trans hb1) (hb2.trans hB2)
  have hb_pos : 0 < b := b_pos_of_mem hbB
  have hb_lt1 : b < 1 := iMem_lt_one_of_hi hbB (by decide)
  have hb1' : |b| < 1 := abs_lt_one_of_B hbB
  obtain ⟨c0, a1, hc0, ha1, he1⟩ := hSm
  rw [hok.1.1.1.1.1.1.1.1.1] at hc0
  have hc0' : c0 = 0 := iMem_eq_zero hc0
  obtain ⟨e1_r, he1_m, hSmb⟩ := he1 b hbB
  set a_r := a1 + b * e1_r
  have ha_m : IMem (iAdd st.1.2.1 (iMul B_INT st.1.2.2)) a_r := iMem_add ha1 (iMem_mul hbB he1_m)
  have ha_pos : 0 < a_r := iMem_pos_of_lo ha_m hok.1.1.1.1.1.1.2
  have ha_lt2 : a_r < 2 := by
    have h2 : ((iAdd st.1.2.1 (iMul B_INT st.1.2.2)).2 : ℝ) < SCALE_R + SCALE_R := by
      rw [← scale_cast]; exact_mod_cast hok.1.1.1.1.1.2
    have h3 : ((iAdd st.1.2.1 (iMul B_INT st.1.2.2)).2 : ℝ) / SCALE_R < 2 := by
      rw [div_lt_iff₀ scale_r_pos]; linarith
    exact lt_of_le_of_lt ha_m.2 h3
  have hw_le_a : S.deriv b ≤ a_r := iMem_le_of_hi_le_lo (hSd b hbB) ha_m hok.1.1.1.1.2
  have hSmb_eq : S.mean b = a_r * b := by rw [hSmb, hc0']; dsimp only [a_r]; ring
  have hb'_lo : B_LO_R ≤ a_r * b := by
    have h1 : B_LO_R ≤ loR * a_r := iMem_le_of_hi_le_lo iMem_B_LO (iMem_mul hlo ha_m) hok.1.1.1.1.1.1.1.1.2
    nlinarith only [h1, hb1, ha_pos]
  have hb'_hi : a_r * b ≤ B_HI_R := by
    have h1 : hiR * a_r ≤ B_HI_R := iMem_le_of_hi_le_lo (iMem_mul hhi ha_m) iMem_B_HI hok.1.1.1.1.1.1.1.2
    nlinarith only [h1, hb2, ha_pos]
  obtain ⟨gf, ⟨g0, g1, hg0, hg1, hg2e⟩, hg_le⟩ := hSp
  obtain ⟨g2, hg2, hgfb⟩ := hg2e b hbB
  set k_r := g2 + A_LYAP_R * (a_r * (a_r - 1))
  have hk_m : IMem (iAdd st.2.2.2.2 (iMul A_LYAP_I (iMul (iAdd st.1.2.1 (iMul B_INT st.1.2.2))
      (iSub' (iAdd st.1.2.1 (iMul B_INT st.1.2.2)) iOne)))) k_r :=
    iMem_add hg2 (iMem_mul iMem_A_LYAP (iMem_mul ha_m (iMem_sub ha_m iMem_one)))
  have hk_neg : k_r < 0 := iMem_lt_zero_of_hi hk_m hok.1.1.1.2
  have hq1 : DRIFT_R ≤ g0 + loR * (g1 + loR * k_r) :=
    iMem_le_of_hi_le_lo iMem_DRIFT (iMem_add hg0 (iMem_mul hlo (iMem_add hg1 (iMem_mul hlo hk_m)))) hok.1.1.2
  have hq2 : DRIFT_R ≤ g0 + hiR * (g1 + hiR * k_r) :=
    iMem_le_of_hi_le_lo iMem_DRIFT (iMem_add hg0 (iMem_mul hhi (iMem_add hg1 (iMem_mul hhi hk_m)))) hok.1.2
  have hqb : DRIFT_R ≤ g0 + g1 * b + k_r * b ^ 2 := by
    by_cases heq : loR = hiR
    · have : b = loR := by linarith only [heq, hb1, hb2]
      rw [this]; linarith only [hq1]
    · have hlt : 0 < hiR - loR := by
        rcases lt_or_gt_of_ne heq with h | h <;> linarith only [h, hb1, hb2]
      have hid : (hiR - loR) * (g0 + g1 * b + k_r * b ^ 2) -
          (hiR - b) * (g0 + loR * (g1 + loR * k_r)) -
          (b - loR) * (g0 + hiR * (g1 + hiR * k_r)) =
          (-k_r) * (hiR - loR) * (b - loR) * (hiR - b) := by ring
      have hnn : 0 ≤ (-k_r) * (hiR - loR) * (b - loR) * (hiR - b) := by
        have h1 : 0 ≤ (-k_r) * (hiR - loR) := by nlinarith only [hk_neg, hlt]
        have h2 : 0 ≤ (-k_r) * (hiR - loR) * (b - loR) := mul_nonneg h1 (by linarith only [hb1])
        exact mul_nonneg h2 (by linarith only [hb2])
      nlinarith only [hid, hnn, hlt, hb1, hb2, hq1, hq2]
  let G : S.α → SigGate := fun i => if i ∈ S.sig then
    { α := H.α, sig := ∅, fn := H.fn, hmono := H.hmono } else SigGate.id0
  let P := plugMany S.fn S.hmono G
  have hGm : (fun i => (G i).mean 0) = sigBias S.sig b := by
    funext i; dsimp only [G, sigBias]; split_ifs
    · simp only [SigGate.mean, MonGate.mean0, b, sigBias_empty]
    · exact (SigGate.id0_spec 0).1
  obtain ⟨hPm, _, hPp⟩ := plugMany_spec S.hmono G (b := 0) (by norm_num : |(0 : ℝ)| < 1) (by rw [hGm]; exact validBias_sigBias S.sig hb1')
  refine ⟨{ α := P.α, fn := P.fn, hmono := P.hmono }, ?_, ?_, ?_⟩
  · have h : (expBoolB (fun _ : P.α => (0 : ℝ)) P.fn) = a_r * b := by
      have : expBoolB (fun _ : P.α => (0 : ℝ)) P.fn = P.mean 0 := by
        unfold SigGate.mean; congr 1; funext p; simp [sigBias]
      rw [this, hPm, hGm, ← hSmb_eq]; rfl
    change expBoolB _ _ ≥ _; rw [h]; exact hb'_lo
  · have h : (expBoolB (fun _ : P.α => (0 : ℝ)) P.fn) = a_r * b := by
      have : expBoolB (fun _ : P.α => (0 : ℝ)) P.fn = P.mean 0 := by
        unfold SigGate.mean; congr 1; funext p; simp [sigBias]
      rw [this, hPm, hGm, ← hSmb_eq]; rfl
    change expBoolB _ _ ≤ _; rw [h]; exact hb'_hi
  · have hm' : MonGate.mean0 { α := P.α, fn := P.fn, hmono := P.hmono } = a_r * b := by
      change expBoolB (fun _ : P.α => (0 : ℝ)) P.fn = _
      have : expBoolB (fun _ : P.α => (0 : ℝ)) P.fn = P.mean 0 := by
        unfold SigGate.mean; congr 1; funext p; simp [sigBias]
      rw [this, hPm, hGm, ← hSmb_eq]; rfl
    have hp' : MonGate.psi0 { α := P.α, fn := P.fn, hmono := P.hmono } = S.psi b + S.deriv b * H.psi0 := by
      change psiB C_REAL (fun _ : P.α => (0 : ℝ)) P.fn = _
      have : psiB C_REAL (fun _ : P.α => (0 : ℝ)) P.fn = P.psi 0 := by
        unfold SigGate.psi; congr 1; funext p; simp [sigBias]
      rw [this, hPp, hGm]; congr 1
      have ht : ∀ i : S.α, pivB (sigBias S.sig b) S.fn i * (G i).psi 0 =
          if i ∈ S.sig then pivB (sigBias S.sig b) S.fn i * H.psi0 else 0 := fun i => by
        dsimp only [G]; split_ifs
        · simp only [SigGate.psi, MonGate.psi0, sigBias_empty]
        · rw [(SigGate.id0_spec 0).2.2, mul_zero]
      rw [Finset.sum_congr rfl (fun i _ => ht i), ← Finset.sum_filter,
        show Finset.univ.filter (fun i : S.α => i ∈ S.sig) = S.sig by ext i; simp, ← Finset.sum_mul]; rfl
    unfold MonGate.lyap; rw [hm', hp']
    change H.psi0 / b + A_LYAP_R * b + DRIFT_R / 2 ≤ _
    have hab_pos : 0 < a_r * b := mul_pos ha_pos hb_pos
    have hab_lt2 : a_r * b < 2 := by nlinarith only [ha_pos, ha_lt2, hb_pos, hb_lt1]
    have hSpb : g0 + g1 * b + g2 * b ^ 2 ≤ S.psi b := hgfb ▸ hg_le b hbB
    have hwa : a_r * H.psi0 ≤ S.deriv b * H.psi0 := mul_le_mul_of_nonpos_right hw_le_a hHp
    have hnum : DRIFT_R + (a_r * b) * (H.psi0 / b + A_LYAP_R * b) ≤
        (S.psi b + S.deriv b * H.psi0) + (a_r * b) * (A_LYAP_R * (a_r * b)) := by
      have hc : (a_r * b) * (H.psi0 / b) = a_r * H.psi0 := by field_simp
      rw [mul_add, hc]
      have hkd : g0 + g1 * b + k_r * b ^ 2 = (g0 + g1 * b + g2 * b ^ 2) + A_LYAP_R * (a_r * (a_r - 1)) * b ^ 2 := by
        dsimp only [k_r]; ring
      have ha2 : (a_r * b) * (A_LYAP_R * b) + A_LYAP_R * (a_r * (a_r - 1)) * b ^ 2 =
          (a_r * b) * (A_LYAP_R * (a_r * b)) := by ring
      linarith only [hqb, hSpb, hwa, hkd, ha2]
    have h1 : DRIFT_R / 2 ≤ DRIFT_R / (a_r * b) := by
      rw [div_le_div_iff₀ (by norm_num) hab_pos]
      have hd : 0 ≤ DRIFT_R := by unfold DRIFT_R; norm_num
      exact mul_le_mul_of_nonneg_left hab_lt2.le hd
    have h2 : DRIFT_R / (a_r * b) + (H.psi0 / b + A_LYAP_R * b) ≤
        (S.psi b + S.deriv b * H.psi0) / (a_r * b) + A_LYAP_R * (a_r * b) := by
      have hd_eq : ∀ u v : ℝ, u / (a_r * b) + v = (u + (a_r * b) * v) / (a_r * b) := fun u v => by
        rw [add_div, mul_div_cancel_left₀ _ hab_pos.ne']
      rw [hd_eq, hd_eq]; exact div_le_div_of_nonneg_right hnum hab_pos.le
    linarith only [h1, h2]

private lemma sigGate_eval0 (P : SigGate) :
    expBoolB (fun _ : P.α => (0 : ℝ)) P.fn = P.mean 0 ∧
    psiB C_REAL (fun _ : P.α => (0 : ℝ)) P.fn = P.psi 0 := by
  have h : (fun _ : P.α => (0 : ℝ)) = sigBias P.sig 0 := funext fun _ => by unfold sigBias; split <;> rfl
  exact ⟨congrArg (fun y => expBoolB y P.fn) h, congrArg (fun y => psiB C_REAL y P.fn) h⟩

private lemma closingZ_gate (R : SelfDualMarked) (H : MonGate) (hb1 : |H.mean0| < 1) :
    let b := H.mean0
    let x := bias3 0 b (-b)
    ∃ F : MonGate, F.mean0 = coreFhat 0 R.m 0 0 0 b (-b) ∅ ∧
      F.psi0 = psiCoreR (fun _ => 0) (fun _ => R.m) x +
        edgeQ x 0 * privTerm C_REAL (R.m * 0) R.m (psiB C_REAL (Option.elim' 0 (fun _ : R.β => 0)) R.B) 0 (edgeEstar x 0) +
        4 * (edgeQ x 1 * privTerm C_REAL (R.m * b) R.m (psiB C_REAL (Option.elim' b (fun _ : R.β => 0)) R.B) b (edgeEstar x 1)) +
        4 * (edgeQ x 4 * privTerm C_REAL (R.m * (-b)) R.m (psiB C_REAL (Option.elim' (-b) (fun _ : R.β => 0)) R.B) (-b) (edgeEstar x 4)) +
        4 * (coreFhat 0 R.m 0 0 0 b (-b) {1} * H.psi0) +
        4 * (coreFhat 0 R.m 0 0 0 b (-b) {4} * H.psi0) := by
  intro b _x
  let H0 : SigGate := { α := H.α, sig := ∅, fn := H.fn, hmono := H.hmono }
  let Hd : SigGate := { α := H.α, sig := ∅, fn := dualGate H.fn, hmono := dualGate_mono H.hmono }
  let G : Fin 9 ⊕ (i : Fin 9) × R.β → SigGate := fun
    | Sum.inl i => if i = 0 then SigGate.id0 else if isV i then Hd else H0
    | Sum.inr _ => SigGate.id0
  have hH0_m : H0.mean 0 = b := (sigGate_eval0 H0).1.symm
  have hH0_p : H0.psi 0 = H.psi0 := (sigGate_eval0 H0).2.symm
  have hd_sp : Hd.mean 0 = -b ∧ Hd.psi 0 = H.psi0 := by
    have h := dualGate_spec C_REAL (fun _ : H.α => (0 : ℝ)) H.fn
    have hneg0 : (fun _ : H.α => -(0 : ℝ)) = fun _ => 0 := funext fun _ => neg_zero
    rw [hneg0] at h
    exact ⟨(sigGate_eval0 Hd).1.symm.trans h.1, (sigGate_eval0 Hd).2.symm.trans h.2⟩
  have hGe : (fun w => (G w).mean 0) = Sum.elim (bias3 0 b (-b)) (fun _ => 0) := by
    funext w; cases w with
    | inl i =>
      dsimp only [G, Sum.elim_inl, bias3]; split_ifs
      · exact (SigGate.id0_spec 0).1
      · exact hd_sp.1
      · exact hH0_m
    | inr _ => exact (SigGate.id0_spec 0).1
  have hvb := validBias_bias3 (by norm_num : |(0 : ℝ)| < 1) hb1 (by rw [abs_neg]; exact hb1)
  obtain ⟨hPm, _, hPp⟩ := plugMany_spec (agInject_mono fun _ : Fin 9 => R.hmono) G (b := 0) (by norm_num : |(0 : ℝ)| < 1)
    (by rw [hGe]; exact validBias_elim_sum hvb vb0)
  let P := plugMany (agInject fun _ : Fin 9 => R.B) (agInject_mono fun _ => R.hmono) G
  have hsp := agSimple_eval R (by norm_num : |(0 : ℝ)| < 1) hb1 (by rw [abs_neg]; exact hb1)
  refine ⟨{ α := P.α, fn := P.fn, hmono := P.hmono }, ?_, ?_⟩
  · change expBoolB (fun _ : P.α => (0 : ℝ)) P.fn = _
    rw [(sigGate_eval0 P).1, hPm, hGe, hsp.1]
  · change psiB C_REAL (fun _ : P.α => (0 : ℝ)) P.fn = _
    rw [(sigGate_eval0 P).2, hPp, hGe, Fintype.sum_sum_type]
    have hr0 : ∑ p : (i : Fin 9) × R.β, pivB (Sum.elim (bias3 0 b (-b)) (fun _ => 0))
        (agInject fun _ => R.B) (Sum.inr p) * (G (Sum.inr p)).psi 0 = 0 :=
      Finset.sum_eq_zero fun _ _ => show _ * SigGate.id0.psi 0 = 0 by rw [(SigGate.id0_spec 0).2.2, mul_zero]
    have hl : ∑ i : Fin 9, pivB (Sum.elim (bias3 0 b (-b)) (fun _ => 0))
        (agInject fun _ => R.B) (Sum.inl i) * (G (Sum.inl i)).psi 0 =
        4 * (coreFhat 0 R.m 0 0 0 b (-b) {1} * H.psi0) +
        4 * (coreFhat 0 R.m 0 0 0 b (-b) {4} * H.psi0) := by
      have hs := sum_fin9_split3 (fun i => pivB (Sum.elim (bias3 0 b (-b)) (fun _ => 0))
        (agInject fun _ => R.B) (Sum.inl i) * (G (Sum.inl i)).psi 0)
        (g0 := 0) (gU := coreFhat 0 R.m 0 0 0 b (-b) {1} * H.psi0)
        (gV := coreFhat 0 R.m 0 0 0 b (-b) {4} * H.psi0)
        (show _ * SigGate.id0.psi 0 = 0 by rw [(SigGate.id0_spec 0).2.2, mul_zero])
        (fun i hi0 hiV => by
          have hG : G (Sum.inl i) = H0 := by simp only [G, hi0, hiV, ↓reduceIte, Bool.false_eq_true]
          rw [hG, hsp.2.2.1 i hi0 hiV, hH0_p])
        (fun i hiV => by
          have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hiV
          have hG : G (Sum.inl i) = Hd := by simp only [G, hi0, hiV, ↓reduceIte]
          rw [hG, hsp.2.2.2.1 i hiV, hd_sp.2])
      linarith only [hs]
    rw [hr0, add_zero, hl, hsp.2.2.2.2, ← add_assoc]

lemma checkClosingZ_sound {env : Env} (henv : ValidEnv env) (hok : checkClosingZ env = true) :
    ∀ H : MonGate, IMem B_INT H.mean0 → 0 < H.psi0 →
      ∃ F : MonGate, F.mean0 = 0 ∧ 0 < F.psi0 := by
  intro H hbB hHp
  obtain ⟨hln2, hiv, hlgB, hAb, heq16, _, _, _, _, _, _, _, _, _, _⟩ := henv
  unfold checkClosingZ at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hz_ok, hp1_lo⟩, hp4_lo⟩, hpsi_lo⟩ := hok
  unfold closingZStep at hz_ok hp1_lo hp4_lo hpsi_lo; dsimp only at hz_ok hp1_lo hp4_lo hpsi_lo
  simp only [Bool.and_eq_true] at hz_ok
  obtain ⟨_, hu0, _, hp1, hp4, hpsi_c⟩ :=
    coreZLD_sound hln2 hiv hlgB hAb.2.2.2.2.2 hAb.1 jMem_var hz_ok.1.1.1.1.1.1
  have hnv := jMem_neg jMem_var
  obtain ⟨_, hQ0, hE0⟩ := edge0_sound hiv jMem_var hnv hz_ok.1.1.1.1.1.2 (fun _ => 0) (fun _ _ => by norm_num)
  obtain ⟨_, hQ1, hE1⟩ := edge1_sound hiv jMem_zero jMem_var hnv hz_ok.1.1.1.1.2
  obtain ⟨_, hQ4, hE4⟩ := edge4_sound hiv jMem_zero jMem_var hnv hz_ok.1.1.1.2
  obtain ⟨_, hpl0⟩ := plainStep_sound hAb heq16 jMem_zero hE0 hz_ok.1.1.2
  obtain ⟨_, hpl1⟩ := plainStep_sound hAb heq16 jMem_var hE1 hz_ok.1.2
  obtain ⟨_, hpl4⟩ := plainStep_sound hAb heq16 hnv hE4 hz_ok.2
  set b := H.mean0
  have hb1 := abs_lt_one_of_B hbB
  have hQpos : ∀ i : Fin 9, ∀ t, IMem B_INT t → 0 ≤ edgeQ (bias3 0 t (-t)) i := fun i t ht =>
    (edgeQ_pos (validBias_bias3 (by norm_num) (abs_lt_one_of_B ht) (by rw [abs_neg]; exact abs_lt_one_of_B ht)) i).le
  have hzpsi_ge :=
    jGe_mono (jGe_add (jGe_add (jGe_mem_add hpsi_c (jGe_mul_nonneg hQ0 (hQpos 0) hpl0))
      (jGe_mulI_nonneg (jGe_mul_nonneg hQ1 (hQpos 1) hpl1) (by omega : (0 : Int) ≤ 4)))
      (jGe_mulI_nonneg (jGe_mul_nonneg hQ4 (hQpos 4) hpl4) (by omega : (0 : Int) ≤ 4)))
      (fun t _ => le_of_eq (show _ =
        let x := bias3 0 t (-t); let R := baseR 16
        psiCoreR (fun _ => 0) (fun _ => R.m) x +
        edgeQ x 0 * privTerm C_REAL (R.m * 0) R.m (psiB C_REAL (Option.elim' 0 (fun _ : R.β => 0)) R.B) 0 (edgeEstar x 0) +
        4 * (edgeQ x 1 * privTerm C_REAL (R.m * t) R.m (psiB C_REAL (Option.elim' t (fun _ : R.β => 0)) R.B) t (edgeEstar x 1)) +
        4 * (edgeQ x 4 * privTerm C_REAL (R.m * (-t)) R.m (psiB C_REAL (Option.elim' (-t) (fun _ : R.β => 0)) R.B) (-t) (edgeEstar x 4)) by dsimp only; push_cast; ring))
  obtain ⟨F, hFm, hFp⟩ := closingZ_gate (baseR 16) H hb1
  refine ⟨F, hFm.trans (hu0 b), ?_⟩
  obtain ⟨gf, hgm, hgle⟩ := hzpsi_ge
  have hz_pos : 0 < gf b := iMem_pos_of_lo (jVal_mem hgm hbB) hpsi_lo
  have hp1_pos : 0 < coreFhat 0 (baseR 16).m 0 0 0 b (-b) {1} := iMem_pos_of_lo (jVal_mem hp1 hbB) hp1_lo
  have hp4_pos : 0 < coreFhat 0 (baseR 16).m 0 0 0 b (-b) {4} := iMem_pos_of_lo (jVal_mem hp4 hbB) hp4_lo
  have hgleb := hgle b hbB; dsimp only at hgleb hFp
  have hpos1 : 0 < coreFhat 0 (baseR 16).m 0 0 0 b (-b) {1} * H.psi0 := mul_pos hp1_pos hHp
  have hpos4 : 0 < coreFhat 0 (baseR 16).m 0 0 0 b (-b) {4} * H.psi0 := mul_pos hp4_pos hHp
  linarith only [hFp, hz_pos, hpos1, hpos4, hgleb]

end C71a

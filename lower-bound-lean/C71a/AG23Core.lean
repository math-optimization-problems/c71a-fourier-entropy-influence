module

public import C71a.FourierBiased

@[expose] public section

namespace C71a


def isRowColAllTrue (x : Fin 9 → Bool) : Bool :=
  (x 0 && x 1 && x 2) || (x 3 && x 4 && x 5) || (x 6 && x 7 && x 8) ||
  (x 0 && x 3 && x 6) || (x 1 && x 4 && x 7) || (x 2 && x 5 && x 8)

def isDiagAllFalse (x : Fin 9 → Bool) : Bool :=
  (!x 0 && !x 4 && !x 8) || (!x 1 && !x 5 && !x 6) || (!x 2 && !x 3 && !x 7) ||
  (!x 0 && !x 5 && !x 7) || (!x 1 && !x 3 && !x 8) || (!x 2 && !x 4 && !x 6)

def coreL (x : Fin 9 → Bool) : ℤ :=
  (if isRowColAllTrue x then 1 else 0) - (if isDiagAllFalse x then 1 else 0)

def edgeBit (i j : Fin 9) : Bool :=
  !(i.val / 3 == j.val / 3 || i.val % 3 == j.val % 3)

def edgeSign (i j : Fin 9) : ℝ := boolSign (edgeBit i j)

def onEdge (i : Fin 9) (x : Fin 9 → Bool) : Bool :=
  (List.finRange 9).all (fun j => j == i || x j == edgeBit i j)

def edgeU (i : Fin 9) (j : Fin 9) : Bool := if j = i then false else edgeBit i j

def edgeV (i : Fin 9) (j : Fin 9) : Bool := if j = i then true else edgeBit i j

def natToBits (n : Nat) (i : Fin 9) : Bool := (n / 2 ^ i.val) % 2 == 1

def bitsToNatAux (x : Fin 9 → Bool) : (k : Nat) → k ≤ 9 → Nat
  | 0, _ => 0
  | k + 1, hk => bitsToNatAux x k (by omega) + if x ⟨k, hk⟩ then 2 ^ k else 0

def bitsToNat (x : Fin 9 → Bool) : Nat := bitsToNatAux x 9 (by omega)

lemma bitsToNatAux_lt (x : Fin 9 → Bool) : ∀ (k : Nat) (hk : k ≤ 9), bitsToNatAux x k hk < 2 ^ k
  | 0, _ => by simp [bitsToNatAux]
  | k + 1, hk => by
    have ih := bitsToNatAux_lt x k (by omega)
    simp only [bitsToNatAux, Nat.pow_succ]; cases x ⟨k, hk⟩ <;> simp <;> omega

lemma bitsToNat_lt (x : Fin 9 → Bool) : bitsToNat x < 512 := bitsToNatAux_lt x 9 (by omega)

def corePropsCheck : Bool :=
  (List.range 512).all fun n =>
    let x := natToBits n
    let rc := isRowColAllTrue x
    let dg := isDiagAllFalse x
    let l := coreL x
    let edges := (List.finRange 9).filter (fun i => onEdge i x)
    (!(rc && dg)) &&
    (if l == 0 then edges.length == 1 else edges.length == 0) &&
    ((List.finRange 9).all fun j =>
      if x j then true else
        let y := Function.update x j true
        let ly := coreL y
        (l ≤ ly) &&
        ((List.finRange 9).all fun i =>
          if onEdge i x && j != i then ly == 1 else true))

lemma corePropsCheck_ok : corePropsCheck = true := by decide +kernel

def dualPermFun (i : Fin 9) : Fin 9 :=
  let r := i.val / 3
  let c := i.val % 3
  let r' := (r + c) % 3
  let c' := (r + 3 - c) % 3
  ⟨3 * r' + c', by omega⟩

def dualPerm : Fin 9 ≃ Fin 9 where
  toFun := dualPermFun
  invFun := fun i => dualPermFun (dualPermFun (dualPermFun i))
  left_inv := by decide
  right_inv := by decide

lemma dualPerm_zero : dualPerm 0 = 0 := by decide

def dualCheck : Bool :=
  (List.range 512).all fun n =>
    let x := natToBits n
    let y : Fin 9 → Bool := fun i => !(x (dualPerm i))
    (coreL y == -coreL x) &&
    ((List.finRange 9).all fun i => onEdge i y == onEdge (dualPerm i) x)

lemma dualCheck_ok : dualCheck = true := by decide +kernel

def agInject {β : Fin 9 → Type*}
    (B : (i : Fin 9) → (Option (β i) → Bool) → Bool) :
    (Fin 9 ⊕ (i : Fin 9) × β i → Bool) → Bool :=
  fun w =>
    let x : Fin 9 → Bool := fun i => w (Sum.inl i)
    match (List.finRange 9).find? (fun i => onEdge i x) with
    | some i => B i (fun | none => x i | some b => w (Sum.inr ⟨i, b⟩))
    | none => isRowColAllTrue x

lemma bitsToNatAux_bit (x : Fin 9 → Bool) (i : Fin 9) :
    ∀ (k : Nat) (hk : k ≤ 9), i.val < k → ((bitsToNatAux x k hk / 2 ^ i.val) % 2 == 1) = x i
  | 0, _, hi => by omega
  | k + 1, hk, hi => by
    simp only [bitsToNatAux]
    by_cases he : i.val = k
    · have hik : i = ⟨k, hk⟩ := Fin.ext he
      rw [hik]; have hlt := bitsToNatAux_lt x k (by omega)
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      cases h : x ⟨k, hk⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · rw [Nat.div_eq_of_lt hlt]; decide
      · rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]; decide
    · have hlt : i.val < k := by omega
      have ih := bitsToNatAux_bit x i k (by omega) hlt
      cases h : x ⟨k, hk⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · exact ih
      · have hsplit : 2 ^ k = 2 ^ i.val * (2 * 2 ^ (k - i.val - 1)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
        rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
        have : (bitsToNatAux x k (by omega) / 2 ^ i.val + 2 * 2 ^ (k - i.val - 1)) % 2 =
            (bitsToNatAux x k (by omega) / 2 ^ i.val) % 2 := by omega
        rw [this]; exact ih

lemma natToBits_bitsToNat (x : Fin 9 → Bool) : natToBits (bitsToNat x) = x := by
  funext i; exact bitsToNatAux_bit x i 9 (by omega) i.isLt

lemma isMonotoneOn_of_single_flip {γ : Type*} [Fintype γ] [DecidableEq γ]
    {F : (γ → Bool) → Bool}
    (hflip : ∀ (x : γ → Bool) (i : γ), x i = false → F x ≤ F (Function.update x i true)) :
    IsMonotoneOn F := by
  intro x y hxy
  suffices ∀ (d : ℕ) (x : γ → Bool),
      (∀ i, x i ≤ y i) → (Finset.univ.filter (fun i : γ => x i ≠ y i)).card = d → F x ≤ F y by
    exact this _ x hxy rfl
  intro d; induction d with
  | zero =>
    intro x _ hd
    have heq : x = y := by
      funext i; by_contra hne
      have hpos : 0 < (Finset.univ.filter (fun i : γ => x i ≠ y i)).card :=
        Finset.card_pos.mpr ⟨i, by simp [hne]⟩
      omega
    subst heq; exact le_rfl
  | succ d ih =>
    intro x hle hd
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : γ => x i ≠ y i)).card)
    have hne : x i ≠ y i := (Finset.mem_filter.mp hi).2
    have hxi : x i = false := by
      have hli := hle i
      cases h1 : x i <;> cases h2 : y i <;> simp_all
      exact absurd hli (by decide)
    have hyi : y i = true := by cases h2 : y i <;> simp_all
    have hstep := hflip x i hxi
    have hle' : ∀ j, Function.update x i true j ≤ y j := by
      intro j; by_cases hj : j = i
      · subst hj; simp [hyi]
      · simp [Function.update_of_ne hj, hle j]
    have hfilt : Finset.univ.filter (fun j : γ => Function.update x i true j ≠ y j) =
        (Finset.univ.filter (fun j : γ => x j ≠ y j)).erase i := by
      ext j; by_cases hj : j = i
      · subst hj; simp [hyi]
      · simp [hj]
    exact hstep.trans (ih _ hle' (by rw [hfilt, Finset.card_erase_of_mem hi, hd]; omega))

lemma core_zero_unique_edge (x : Fin 9 → Bool) :
    (coreL x = 0 → ∃! i : Fin 9, onEdge i x = true) ∧
    (coreL x ≠ 0 → ∀ i : Fin 9, onEdge i x = false) ∧
    (coreL x = 1 → isRowColAllTrue x = true) ∧
    (coreL x = -1 → isRowColAllTrue x = false) ∧
    (coreL x = 1 ∨ coreL x = 0 ∨ coreL x = -1) := by
  have hcheck : ∀ n : Fin 512,
      let x := natToBits n.val
      (!(isRowColAllTrue x && isDiagAllFalse x) &&
       (if coreL x == 0 then ((List.finRange 9).filter (fun i => onEdge i x)).length == 1
        else ((List.finRange 9).filter (fun i => onEdge i x)).length == 0)) = true := by
    intro n
    have hc := List.all_eq_true.mp corePropsCheck_ok n.val (List.mem_range.mpr n.isLt)
    simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨hc.1.1, hc.1.2⟩
  have hn := hcheck ⟨bitsToNat x, bitsToNat_lt x⟩
  rw [natToBits_bitsToNat] at hn
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hn
  rcases hn with ⟨hdisj, hlen⟩
  have hval : coreL x = 1 ∨ coreL x = 0 ∨ coreL x = -1 := by
    unfold coreL
    cases hrc : isRowColAllTrue x <;> cases hdg : isDiagAllFalse x <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, hval⟩
  · intro hz
    simp only [hz, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hlen
    obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨i, ?_, ?_⟩
    · have hm : i ∈ (List.finRange 9).filter (fun j => onEdge j x) := by rw [hi]; simp
      exact (List.mem_filter.mp hm).2
    · intro j hj
      have hm : j ∈ (List.finRange 9).filter (fun j => onEdge j x) :=
        List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩
      rw [hi] at hm; exact List.mem_singleton.mp hm
  · intro hnz i
    have hne : (coreL x == 0) = false := beq_false_of_ne hnz
    simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, List.length_eq_zero_iff] at hlen
    by_contra ht
    have hm : i ∈ (List.finRange 9).filter (fun j => onEdge j x) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, Bool.eq_true_of_not_eq_false ht⟩
    rw [hlen] at hm; exact List.not_mem_nil hm
  · intro h1; unfold coreL at h1
    cases hrc : isRowColAllTrue x <;> cases hdg : isDiagAllFalse x <;> simp_all
  · intro hm1; unfold coreL at hm1
    cases hrc : isRowColAllTrue x <;> cases hdg : isDiagAllFalse x <;> simp_all

lemma core_step_mono (x : Fin 9 → Bool) (j : Fin 9) (hj : x j = false) :
    coreL x ≤ coreL (Function.update x j true) ∧
    (∀ i : Fin 9, onEdge i x = true → j ≠ i → coreL (Function.update x j true) = 1) := by
  have hc := List.all_eq_true.mp corePropsCheck_ok (bitsToNat x) (List.mem_range.mpr (bitsToNat_lt x))
  rw [natToBits_bitsToNat] at hc
  simp only [Bool.and_eq_true] at hc
  have hcj := List.all_eq_true.mp hc.2 j (List.mem_finRange j)
  simp only [hj, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcj
  refine ⟨hcj.1, fun i hi hne => ?_⟩
  have hci := List.all_eq_true.mp hcj.2 i (List.mem_finRange i)
  have hbne : (j != i) = true := bne_iff_ne.mpr hne
  simp [hi, hbne] at hci
  exact hci

lemma onEdge_indep_i (i : Fin 9) (x : Fin 9 → Bool) (b : Bool) :
    onEdge i (Function.update x i b) = onEdge i x := by
  unfold onEdge; congr 1; funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private lemma find?_finRange_eq_some {p : Fin 9 → Bool} {i0 : Fin 9}
    (h0 : p i0 = true) (huniq : ∀ j, p j = true → j = i0) :
    (List.finRange 9).find? p = some i0 := by
  cases hf : (List.finRange 9).find? p with
  | none =>
    exfalso; have := List.find?_eq_none.mp hf i0 (List.mem_finRange i0); simp [h0] at this
  | some j =>
    congr 1; exact huniq j (List.find?_some hf)

lemma boolSign_agInject {β : Fin 9 → Type*}
    (B : (i : Fin 9) → (Option (β i) → Bool) → Bool)
    (w : Fin 9 ⊕ (i : Fin 9) × β i → Bool) :
    let x := fun i => w (Sum.inl i)
    boolSign (agInject B w) =
      (coreL x : ℝ) + ∑ i : Fin 9,
        (if onEdge i x then (1 : ℝ) else 0) *
          boolSign (B i (fun | none => x i | some b => w (Sum.inr ⟨i, b⟩))) := by
  intro x
  obtain ⟨h0, hnz, h1, hm1, hval⟩ := core_zero_unique_edge x
  unfold agInject
  dsimp only
  have hxdef : (fun i => w (Sum.inl i)) = x := rfl
  rcases hval with hc | hc | hc
  · have hno := hnz (by omega)
    have hfind : (List.finRange 9).find? (fun i => onEdge i x) = none :=
      List.find?_eq_none.mpr (fun i _ => by simp [hno i])
    rw [hxdef, hfind, h1 hc]
    simp only [hno, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      add_zero, boolSign, hc, Int.cast_one]
  · obtain ⟨i0, hi0, huniq⟩ := h0 hc
    have hfind : (List.finRange 9).find? (fun i => onEdge i x) = some i0 :=
      find?_finRange_eq_some hi0 huniq
    rw [hxdef, hfind, hc]
    simp only [Int.cast_zero, zero_add]
    rw [Finset.sum_eq_single i0]
    · simp [hi0, x]
    · intro j _ hne
      have hf : onEdge j x = false := by
        by_contra ht; exact hne (huniq j (Bool.eq_true_of_not_eq_false ht))
      simp [hf]
    · intro habs; exact absurd (Finset.mem_univ i0) habs
  · have hno := hnz (by omega)
    have hfind : (List.finRange 9).find? (fun i => onEdge i x) = none :=
      List.find?_eq_none.mpr (fun i _ => by simp [hno i])
    rw [hxdef, hfind, hm1 hc]
    simp only [hno, Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      add_zero, boolSign, hc, Int.cast_neg, Int.cast_one]

lemma agInject_mono {β : Fin 9 → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    {B : (i : Fin 9) → (Option (β i) → Bool) → Bool}
    (hB : ∀ i, IsMonotoneOn (B i)) : IsMonotoneOn (agInject B) := by
  apply isMonotoneOn_of_single_flip
  intro w k hk
  cases k with
  | inr p =>
    rcases p with ⟨i0, b0⟩
    have hx : (fun i => Function.update w (Sum.inr ⟨i0, b0⟩) true (Sum.inl i)) =
        fun i => w (Sum.inl i) := by funext i; simp
    unfold agInject; simp only [hx]
    split
    · rename_i i _
      by_cases hi : i = i0
      · subst hi; apply hB i; intro o; cases o with
        | none => simp
        | some b => by_cases hb : b = b0 <;> simp [hb]
      · exact le_of_eq (congrArg (B i) (by funext o; cases o <;> simp [hi]))
    · exact le_rfl
  | inl j =>
    let x := fun i => w (Sum.inl i)
    let y := Function.update x j true
    have hxdef : (fun i => w (Sum.inl i)) = x := rfl
    have hy : (fun i => Function.update w (Sum.inl j) true (Sum.inl i)) = y := by
      funext i; by_cases h : i = j <;> simp [h, x, y]
    have hxj : x j = false := hk
    obtain ⟨_, hiso⟩ := core_step_mono x j hxj
    obtain ⟨h0, hnzX, h1X, hm1X, hval⟩ := core_zero_unique_edge x
    obtain ⟨h0Y, hnzY, h1Y, _, _⟩ := core_zero_unique_edge y
    rcases hval with hc | hc | hc
    · have hmono := (core_step_mono x j hxj).1
      have hcY : coreL y = 1 := by
        obtain ⟨_, _, _, _, hvY⟩ := core_zero_unique_edge y
        change coreL x ≤ coreL y at hmono
        omega
      have hfindY : (List.finRange 9).find? (fun i => onEdge i y) = none :=
        List.find?_eq_none.mpr (fun i _ => by simp [hnzY (by omega) i])
      unfold agInject; dsimp only; rw [hy, hfindY, h1Y hcY]; exact Bool.le_true _
    · obtain ⟨i0, hi0, huniqX⟩ := h0 hc
      by_cases hji : j = i0
      · subst hji
        have hi0Y : onEdge j y = true := by rw [← hi0]; exact onEdge_indep_i j x true
        have hcY : coreL y = 0 := by
          by_contra hne; exact absurd hi0Y (by simp [hnzY hne j])
        obtain ⟨iY, hiY, huniqY⟩ := h0Y hcY
        have hfindX : (List.finRange 9).find? (fun i => onEdge i x) = some j :=
          find?_finRange_eq_some hi0 huniqX
        have hfindY : (List.finRange 9).find? (fun i => onEdge i y) = some j :=
          find?_finRange_eq_some hi0Y (fun k hk' => (huniqY k hk').trans (huniqY j hi0Y).symm)
        unfold agInject; dsimp only; rw [hxdef, hy, hfindX, hfindY]
        apply hB j; intro o; cases o <;> simp
      · have hcY : coreL y = 1 := hiso i0 hi0 hji
        have hfindY : (List.finRange 9).find? (fun i => onEdge i y) = none :=
          List.find?_eq_none.mpr (fun i _ => by simp [hnzY (by omega) i])
        unfold agInject; dsimp only; rw [hy, hfindY, h1Y hcY]; exact Bool.le_true _
    · have hfindX : (List.finRange 9).find? (fun i => onEdge i x) = none :=
        List.find?_eq_none.mpr (fun i _ => by simp [hnzX (by omega) i])
      unfold agInject; dsimp only; rw [hxdef, hfindX, hm1X hc]
      exact Bool.false_le _

noncomputable def binEnt2 (s : ℝ) : ℝ := entH s + entH (1 - s)

noncomputable def edgeQ (x : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  (1 / 256 : ℝ) * ∏ j ∈ Finset.univ.erase i, (1 + edgeSign i j * x j)

noncomputable def edgeEstar (x : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  -(Real.log (edgeQ x i) / Real.log 2) + ∑ j ∈ Finset.univ.erase i, binEnt2 ((1 + x j) / 2)

noncomputable def indEdgeR (i : Fin 9) (x : Fin 9 → Bool) : ℝ :=
  if onEdge i x then 1 else 0

lemma fhatB_indEdge {x : Fin 9 → ℝ} (hx : ValidBias x) (i : Fin 9) (S : Finset (Fin 9)) :
    fhatB x (indEdgeR i) S =
      if i ∈ S then 0
      else edgeQ x i * ∏ j ∈ S, bitChi (x j) (edgeBit i j) := by
  have hind : ∀ z : Fin 9 → Bool, indEdgeR i z * chiB x S z =
      ∏ j : Fin 9, (if j = i then (if j ∈ S then bitChi (x j) (z j) else 1)
                    else (if z j = edgeBit i j then (if j ∈ S then bitChi (x j) (z j) else 1) else 0)) := by
    intro z
    by_cases he : onEdge i z = true
    · have hall : ∀ j : Fin 9, j ≠ i → z j = edgeBit i j := by
        intro j hne
        have := List.all_eq_true.mp he j (List.mem_finRange j)
        simp [hne] at this; exact this
      simp only [indEdgeR, he, ↓reduceIte, one_mul, chiB]
      rw [show (∏ j ∈ S, bitChi (x j) (z j)) = ∏ j : Fin 9, if j ∈ S then bitChi (x j) (z j) else 1 by
        rw [Finset.prod_ite_mem, Finset.univ_inter]]
      apply Finset.prod_congr rfl; intro j _
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, hall j hji]
    · simp only [indEdgeR, Bool.not_eq_true] at *
      have he' : onEdge i z = false := he
      simp only [he', Bool.false_eq_true, ↓reduceIte, zero_mul]
      have hex : ∃ j : Fin 9, j ≠ i ∧ z j ≠ edgeBit i j := by
        by_contra hall; push Not at hall
        have ht : onEdge i z = true := List.all_eq_true.mpr fun j _ => by
          by_cases hji : j = i
          · simp [hji]
          · simp [hall j hji]
        rw [he'] at ht; exact absurd ht (by decide)
      obtain ⟨j, hne, hne2⟩ := hex
      symm; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hne2)]
  unfold fhatB; simp_rw [hind]
  rw [expB_prod x (fun j b => if j = i then (if j ∈ S then bitChi (x j) b else 1)
    else (if b = edgeBit i j then (if j ∈ S then bitChi (x j) b else 1) else 0))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, bitChi_mean (hx i), zero_mul]
  · simp only [hi, ↓reduceIte, mul_one, bitWt_sum, one_mul]
    have hfactor : ∀ j ∈ Finset.univ.erase i,
        bitWt (x j) false * (if j = i then (if j ∈ S then bitChi (x j) false else 1)
          else if false = edgeBit i j then (if j ∈ S then bitChi (x j) false else 1) else 0) +
        bitWt (x j) true * (if j = i then (if j ∈ S then bitChi (x j) true else 1)
          else if true = edgeBit i j then (if j ∈ S then bitChi (x j) true else 1) else 0) =
        ((1 + edgeSign i j * x j) / 2) * (if j ∈ S then bitChi (x j) (edgeBit i j) else 1) := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [hji, ↓reduceIte]
      cases h : edgeBit i j <;> by_cases hjS : j ∈ S <;>
        simp only [h, hjS, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, bitWt, edgeSign, boolSign] <;> ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    have hS : ∏ j ∈ Finset.univ.erase i, (if j ∈ S then bitChi (x j) (edgeBit i j) else 1) =
        ∏ j ∈ S, bitChi (x j) (edgeBit i j) := by
      rw [Finset.prod_ite_mem]
      congr 1; ext j; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
        and_iff_right_iff_imp]
      intro hj; exact fun h => hi (h ▸ hj)
    rw [hS, edgeQ]; ring

lemma edgeQ_pos {x : Fin 9 → ℝ} (hx : ValidBias x) (i : Fin 9) : 0 < edgeQ x i := by
  unfold edgeQ
  apply mul_pos (by norm_num)
  apply Finset.prod_pos; intro j _
  have := abs_lt.mp (hx j)
  cases h : edgeBit i j <;> simp [h, edgeSign, boolSign] <;> linarith

lemma sum_sq_fhatB_indEdge {x : Fin 9 → ℝ} (hx : ValidBias x) (i : Fin 9) :
    ∑ S : Finset (Fin 9), (fhatB x (indEdgeR i) S) ^ 2 = edgeQ x i := by
  have h1 : ∀ j ∈ Finset.univ.erase i,
      1 + (bitChi (x j) (edgeBit i j)) ^ 2 = 2 / (1 + edgeSign i j * x j) := by
    intro j _
    have hv := validBias_var_pos hx j
    have hs := (validBias_sqrt_pos hx j).ne'
    have hsq := validBias_sqrt_sq hx j
    have hp := abs_lt.mp (hx j)
    have h1m : 1 + -x j ≠ 0 := by linarith
    have h1m' : 1 - x j ≠ 0 := by linarith
    have h1p : 1 + x j ≠ 0 := by linarith
    cases h : edgeBit i j <;> simp only [h, bitChi, edgeSign, boolSign, Bool.false_eq_true, ↓reduceIte,
      div_pow, hsq, one_mul, neg_mul] <;> field_simp <;> nlinarith
  have h2 : ∑ S ∈ (Finset.univ.erase i).powerset, ∏ j ∈ S, (bitChi (x j) (edgeBit i j)) ^ 2 =
      ∏ j ∈ Finset.univ.erase i, (1 + (bitChi (x j) (edgeBit i j)) ^ 2) :=
    (Finset.prod_one_add _).symm
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h2
  have hfilt : ∑ S : Finset (Fin 9), (fhatB x (indEdgeR i) S) ^ 2 =
      (edgeQ x i) ^ 2 * ∑ S ∈ (Finset.univ.erase i).powerset,
        ∏ j ∈ S, (bitChi (x j) (edgeBit i j)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ _)]
    · apply Finset.sum_congr rfl; intro S hS
      have hni : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      simp only [fhatB_indEdge hx i S, hni, ↓reduceIte, mul_pow, ← Finset.prod_pow]
    · intro S _ hns
      have hi : i ∈ S := by
        by_contra hni; apply hns; rw [Finset.mem_powerset]
        intro j hj; exact Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hj), Finset.mem_univ j⟩
      simp only [fhatB_indEdge hx i S, hi, ↓reduceIte, sq, zero_mul]
  rw [hfilt, h2]
  have hQne := (edgeQ_pos hx i).ne'
  unfold edgeQ at hQne ⊢
  have hpne : (∏ j ∈ Finset.univ.erase i, (1 + edgeSign i j * x j)) ≠ 0 := by
    intro hz; apply hQne; rw [hz, mul_zero]
  field_simp; ring

lemma sum_entH_fhatB_indEdge {x : Fin 9 → ℝ} (hx : ValidBias x) (i : Fin 9) :
    ∑ S : Finset (Fin 9), entH ((fhatB x (indEdgeR i) S) ^ 2) = edgeQ x i * edgeEstar x i := by
  let q : Fin 9 → ℝ := fun j => (1 + edgeSign i j * x j) / 2
  have hq_pos : ∀ j, 0 < q j := fun j => by
    have := abs_lt.mp (hx j); cases h : edgeBit i j <;> simp [h, q, edgeSign, boolSign] <;> linarith
  have hq_lt1 : ∀ j, q j < 1 := fun j => by
    have := abs_lt.mp (hx j); cases h : edgeBit i j <;> simp [h, q, edgeSign, boolSign] <;> linarith
  have h1mq : ∀ j, 1 - q j = (1 - edgeSign i j * x j) / 2 := fun j => by simp [q]; ring
  have hratio : ∀ j, (bitChi (x j) (edgeBit i j)) ^ 2 = (1 - q j) / q j := by
    intro j
    have hv := validBias_var_pos hx j
    have hsq := validBias_sqrt_sq hx j
    have hp := hq_pos j
    have hax := abs_lt.mp (hx j)
    have h1m : 1 + -x j ≠ 0 := by linarith
    have h1m' : 1 - x j ≠ 0 := by linarith
    have h1p : 1 + x j ≠ 0 := by linarith
    cases h : edgeBit i j <;> simp only [bitChi, q, edgeSign, boolSign, h, Bool.false_eq_true, ↓reduceIte,
      div_pow, hsq, one_mul, neg_mul] at hp ⊢ <;> field_simp <;> ring
  have hQeq : edgeQ x i = ∏ j ∈ Finset.univ.erase i, q j := by
    simp only [edgeQ, q, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; ring
  let pS : Finset (Fin 9) → ℝ := fun S => (fhatB x (indEdgeR i) S) ^ 2
  have hQ := edgeQ_pos hx i
  have hsdiv := sum_entH_div Finset.univ pS hQ (fun S _ => sq_nonneg _) (sum_sq_fhatB_indEdge hx i)
  have hnorm_eq : ∀ S ∈ (Finset.univ.erase i).powerset,
      pS S / edgeQ x i = ∏ j ∈ Finset.univ.erase i, if j ∈ S then (1 - q j) else q j := by
    intro S hS
    have hsub : S ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hS
    have hni : i ∉ S := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
    have hdiv : (edgeQ x i) ^ 2 * (∏ j ∈ S, bitChi (x j) (edgeBit i j)) ^ 2 / edgeQ x i =
        edgeQ x i * ∏ j ∈ S, (bitChi (x j) (edgeBit i j)) ^ 2 := by
      rw [Finset.prod_pow]; have hqn := hQ.ne'; field_simp
    simp only [pS, fhatB_indEdge hx i S, hni, ↓reduceIte, mul_pow]
    rw [hdiv, hQeq, show (∏ j ∈ S, (bitChi (x j) (edgeBit i j)) ^ 2) =
        ∏ j ∈ Finset.univ.erase i, if j ∈ S then (bitChi (x j) (edgeBit i j)) ^ 2 else 1 by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    by_cases hj : j ∈ S
    · simp [hj, hratio j, mul_div_cancel₀ _ (hq_pos j).ne']
    · simp [hj]
  have hsum_norm : ∑ S : Finset (Fin 9), entH (pS S / edgeQ x i) =
      ∑ j ∈ Finset.univ.erase i, binEnt2 ((1 + x j) / 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ.erase i).powerset))]
    · have hpt : ∀ S ∈ (Finset.univ.erase i).powerset,
          entH (pS S / edgeQ x i) =
          ∑ j ∈ Finset.univ.erase i,
            (∏ k ∈ (Finset.univ.erase i).erase j, if k ∈ S then (1 - q k) else q k) *
              entH (if j ∈ S then (1 - q j) else q j) := by
        intro S hS
        rw [hnorm_eq S hS]
        apply entH_prod_exact; intro j _
        by_cases hj : j ∈ S <;> simp [hj, (hq_pos j).le, (sub_pos.mpr (hq_lt1 j)).le]
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      let R := (Finset.univ.erase i).erase j
      have hhj : Finset.univ.erase i = insert j R := (Finset.insert_erase hj).symm
      rw [hhj, Finset.powerset_insert, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact (Finset.notMem_erase j _) (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T)))]
      rw [Finset.sum_image (fun T1 h1 T2 h2 he => by
        rw [← Finset.erase_insert (fun h => Finset.notMem_erase j _ (Finset.mem_powerset.mp h1 h)),
            ← Finset.erase_insert (fun h => Finset.notMem_erase j _ (Finset.mem_powerset.mp h2 h)), he])]
      have hbin : ∑ S ∈ R.powerset, ∏ k ∈ R, (if k ∈ S then 1 - q k else q k) = 1 := by
        have hpa : ∏ k ∈ R, ((1 - q k) + q k) = ∑ S ∈ R.powerset,
            (∏ k ∈ S, (1 - q k)) * ∏ k ∈ R \ S, q k := Finset.prod_add _ _ _
        have h1' : ∏ k ∈ R, ((1 - q k) + q k) = 1 := Finset.prod_eq_one (fun k _ => by ring)
        rw [hpa] at h1'
        exact (Finset.sum_congr rfl fun S hS => by
          have hsub : S ⊆ R := Finset.mem_powerset.mp hS
          rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.filter_notMem_eq_sdiff,
              Finset.inter_eq_right.mpr hsub]).trans h1'
      have h0 : ∑ S ∈ R.powerset, (∏ k ∈ R, if k ∈ S then (1 - q k) else q k) *
          entH (if j ∈ S then (1 - q j) else q j) = entH (q j) := by
        have hp : ∀ S ∈ R.powerset, (if j ∈ S then (1 - q j) else q j) = q j := fun S hS =>
          ite_eq_right_iff.mpr (fun h => absurd (Finset.mem_powerset.mp hS h) (Finset.notMem_erase j _))
        calc ∑ S ∈ R.powerset, (∏ k ∈ R, if k ∈ S then (1 - q k) else q k) *
              entH (if j ∈ S then (1 - q j) else q j)
            = ∑ S ∈ R.powerset, (∏ k ∈ R, if k ∈ S then (1 - q k) else q k) * entH (q j) :=
              Finset.sum_congr rfl (fun S hS => by rw [hp S hS])
          _ = entH (q j) := by rw [← Finset.sum_mul, hbin, one_mul]
      have h1 : ∑ S ∈ R.powerset, (∏ k ∈ R, if k ∈ insert j S then (1 - q k) else q k) *
          entH (if j ∈ insert j S then (1 - q j) else q j) = entH (1 - q j) := by
        have hp : ∀ S ∈ R.powerset,
            (∏ k ∈ R, if k ∈ insert j S then (1 - q k) else q k) =
            ∏ k ∈ R, if k ∈ S then (1 - q k) else q k := fun S _ =>
          Finset.prod_congr rfl (fun k hk => by simp [Finset.ne_of_mem_erase hk])
        calc ∑ S ∈ R.powerset, (∏ k ∈ R, if k ∈ insert j S then (1 - q k) else q k) *
              entH (if j ∈ insert j S then (1 - q j) else q j)
            = ∑ S ∈ R.powerset, (∏ k ∈ R, if k ∈ S then (1 - q k) else q k) * entH (1 - q j) :=
              Finset.sum_congr rfl (fun S hS => by simp only [hp S hS, Finset.mem_insert_self, ↓reduceIte])
          _ = entH (1 - q j) := by rw [← Finset.sum_mul, hbin, one_mul]
      have her : (insert j R).erase j = R := Finset.erase_insert (Finset.notMem_erase j _)
      rw [her, h0, h1]
      unfold binEnt2 q edgeSign
      cases edgeBit i j
      · simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
        have e1 : (1 + -1 * x j) / 2 = 1 - (1 + x j) / 2 := by ring
        rw [e1, sub_sub_cancel, add_comm]
      · simp only [boolSign, ↓reduceIte, one_mul]
    · intro S _ hns
      have hi : i ∈ S := by
        by_contra hni; apply hns; rw [Finset.mem_powerset]
        intro j hj; exact Finset.mem_erase.mpr ⟨fun h => hni (h ▸ hj), Finset.mem_univ j⟩
      simp [pS, fhatB_indEdge hx i S, hi, entH_zero]
  rw [hsum_norm, eq_div_iff hQ.ne'] at hsdiv
  have heQ : entH (edgeQ x i) = -(edgeQ x i * (Real.log (edgeQ x i) / Real.log 2)) := by
    simp [entH, hQ.ne']
  unfold edgeEstar; linarith

noncomputable def coreCond (t a : Fin 9 → ℝ) (x : Fin 9 → Bool) : ℝ :=
  (coreL x : ℝ) + ∑ i : Fin 9, indEdgeR i x * (t i + a i * boolSign (x i))

noncomputable def privTerm (C z a psi x eStar : ℝ) : ℝ :=
  let v := 1 - x ^ 2
  let g := 1 - z ^ 2
  psi + entH g - (entH (v * a ^ 2)) - C * (g - v * a) + (g - v * a ^ 2) * eStar

lemma entH_var_mul_sq {v : ℝ} (hv : 0 < v) (a : ℝ) :
    entH (v * a ^ 2) = v * (entTerm a - a ^ 2 * (Real.log v / Real.log 2)) := by
  rw [entH_mul hv.le (sq_nonneg a), entTerm_eq_entH]
  simp only [entH, hv.ne', ↓reduceIte]; ring

end C71a

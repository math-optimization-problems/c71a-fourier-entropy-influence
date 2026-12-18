module

public import C71a.TableProof

@[expose] public section

namespace C71a


lemma sum_fin9_split3 (g : Fin 9 → ℝ) {g0 gU gV : ℝ}
    (h0 : g 0 = g0) (hU : ∀ i : Fin 9, i ≠ 0 → isV i = false → g i = gU)
    (hV : ∀ i : Fin 9, isV i = true → g i = gV) :
    ∑ i : Fin 9, g i = g0 + 4 * gU + 4 * gV := by
  have hu : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hu]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  rw [h0, hU 1 (by decide) (by decide), hU 2 (by decide) (by decide),
      hU 3 (by decide) (by decide), hU 6 (by decide) (by decide),
      hV 4 (by decide), hV 5 (by decide), hV 7 (by decide), hV 8 (by decide)]
  ring

lemma sum_fin9_const (g : Fin 9 → ℝ) {c : ℝ} (hc : ∀ i : Fin 9, g i = c) :
    ∑ i : Fin 9, g i = 9 * c := by
  simp [hc]

lemma foldl_pair {α β γ : Type*} (f : β → α → β) (g : γ → α → γ) :
    ∀ (l : List α) (b : β) (c : γ),
      (l.foldl (fun p a => (f p.1 a, g p.2 a)) (b, c)).1 = l.foldl f b ∧
      (l.foldl (fun p a => (f p.1 a, g p.2 a)) (b, c)).2 = l.foldl g c
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: l, b, c => foldl_pair f g l (f b a) (g c a)

noncomputable def dotList (n : Nat) (w : Nat → ℝ) (xs : List Int) : ℝ :=
  ∑ d ∈ Finset.range n, (xs.getD d 0 : ℝ) * w d

lemma addBin_len (k : Nat) (v : Int) : ∀ xs : List Int, (addBin k v xs).length = xs.length
  | [] => by cases k <;> rfl
  | _ :: xs => by cases k with | zero => rfl | succ k => simp [addBin, addBin_len k v xs]

lemma addBin_getD (k : Nat) (v : Int) : ∀ (xs : List Int) (d : Nat),
    d < xs.length → (addBin k v xs).getD d 0 = xs.getD d 0 + if d = k then v else 0
  | [], _, hd => by simp at hd
  | _ :: xs, d, hd => by
    cases k with
    | zero => cases d with | zero => simp [addBin] | succ _ => simp [addBin]
    | succ k => cases d with
      | zero => simp [addBin]
      | succ d =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hd
        simpa [addBin] using addBin_getD k v xs d hd

lemma dotList_addBin {n k : Nat} (hk : k < n) (v : Int) (w : Nat → ℝ) {xs : List Int} (hl : xs.length = n) :
    dotList n w (addBin k v xs) = dotList n w xs + (v : ℝ) * w k := by
  unfold dotList
  have hpt : ∀ d ∈ Finset.range n, ((addBin k v xs).getD d 0 : ℝ) * w d =
      (xs.getD d 0 : ℝ) * w d + if d = k then (v : ℝ) * w d else 0 := by
    intro d hd
    rw [addBin_getD k v xs d (hl ▸ Finset.mem_range.mp hd)]
    by_cases hdk : d = k <;> simp [hdk]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) k]
  simp [Finset.mem_range.mpr hk]

lemma dotList_foldl_addBin {α : Type*} (n : Nat) (w : Nat → ℝ) (idx : α → Nat) (val : α → Int) :
    ∀ (l : List α) (xs : List Int), xs.length = n → (∀ a ∈ l, idx a < n) →
      dotList n w (l.foldl (fun acc a => addBin (idx a) (val a) acc) xs) =
        dotList n w xs + (l.map fun a => (val a : ℝ) * w (idx a)).sum
  | [], _, _, _ => by simp
  | a :: l, xs, hl, hlt => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ha : idx a < n := hlt a List.mem_cons_self
    rw [dotList_foldl_addBin n w idx val l _ (by rw [addBin_len, hl])
          (fun b hb => hlt b (List.mem_cons_of_mem a hb)),
        dotList_addBin ha (val a) w hl]; ring

lemma dotList_zero (n : Nat) (w : Nat → ℝ) : dotList n w (List.replicate n 0) = 0 := by
  unfold dotList; apply Finset.sum_eq_zero; intro d hd
  simp [List.getD_eq_getElem?_getD, Finset.mem_range.mp hd]

lemma dotList_eq_of_foldl {α β : Type*} (n : Nat) (w : Nat → ℝ)
    (l1 : List α) (i1 : α → Nat) (v1 : α → Int)
    (l2 : List β) (i2 : β → Nat) (v2 : β → Int)
    (h1 : ∀ a ∈ l1, i1 a < n) (h2 : ∀ b ∈ l2, i2 b < n)
    (heq : l1.foldl (fun acc a => addBin (i1 a) (v1 a) acc) (List.replicate n 0) =
           l2.foldl (fun acc b => addBin (i2 b) (v2 b) acc) (List.replicate n 0)) :
    (l2.map fun b => (v2 b : ℝ) * w (i2 b)).sum = (l1.map fun a => (v1 a : ℝ) * w (i1 a)).sum := by
  have hd := congrArg (dotList n w) heq
  rw [dotList_foldl_addBin n w i1 v1 l1 _ (List.length_replicate) h1,
      dotList_foldl_addBin n w i2 v2 l2 _ (List.length_replicate) h2,
      dotList_zero, zero_add, zero_add] at hd
  exact hd.symm

lemma mem_maskToFinset (n : Nat) (i : Fin 9) : i ∈ maskToFinset n ↔ hasBit n i.val = true := by
  simp [maskToFinset, natToBits, hasBit]

lemma hasBit_finsetToMask (S : Finset (Fin 9)) (i : Fin 9) :
    hasBit (finsetToMask S) i.val = decide (i ∈ S) :=
  congrFun (natToBits_bitsToNat (fun k : Fin 9 => decide (k ∈ S))) i

lemma hasBit_add_pow {cur b k : Nat} (hb : hasBit cur b = false) :
    hasBit (cur + 2 ^ b) k = if k = b then true else hasBit cur k := by
  unfold hasBit at hb ⊢
  have h0 : (cur / 2 ^ b) % 2 = 0 := by simp [beq_eq_false_iff_ne] at hb; omega
  have hpb : 0 < 2 ^ b := Nat.two_pow_pos b
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hkb : k = b
  · subst hkb; rw [Nat.add_div_right _ hpb]; simp; omega
  · simp only [hkb, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hkb with hlt | hgt
    · have hdvd : 2 ^ b = 2 ^ k * (2 * 2 ^ (b - k - 1)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
      rw [hdvd, Nat.add_mul_div_left _ _ hpk]; congr 1; omega
    · have hdvd : 2 ^ k = 2 ^ (b + 1) * 2 ^ (k - b - 1) := by rw [← Nat.pow_add]; congr 1; omega
      have h1 : cur / 2 ^ k = (cur / 2 ^ (b + 1)) / 2 ^ (k - b - 1) := by rw [Nat.div_div_eq_div_mul, hdvd]
      have h2 : (cur + 2 ^ b) / 2 ^ k = ((cur + 2 ^ b) / 2 ^ (b + 1)) / 2 ^ (k - b - 1) := by
        rw [Nat.div_div_eq_div_mul, hdvd]
      have hstep : (cur + 2 ^ b) / 2 ^ (b + 1) = cur / 2 ^ (b + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hpb]; omega
      rw [h1, h2, hstep]

lemma popcnt_foldl (p : Fin 9 → Bool) :
    ((List.finRange 9).foldl (fun acc i => if p i then acc + 1 else acc) 0) =
    (Finset.univ.filter (fun i : Fin 9 => p i = true)).card := by
  have haux : ∀ (l : List (Fin 9)), l.Nodup → ∀ (a : Nat),
      l.foldl (fun acc i => if p i then acc + 1 else acc) a =
      a + (l.toFinset.filter (fun i => p i = true)).card := by
    intro l; induction l with
    | nil => intro _ a; simp
    | cons x xs ih =>
      intro hnd a; obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih hnd']
      by_cases hx : p x = true
      · simp only [hx, ↓reduceIte]
        rw [show (x :: xs).toFinset.filter (fun i => p i = true) =
              insert x (xs.toFinset.filter (fun i => p i = true)) by
              ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hj, hp⟩ => hj.elim Or.inl (fun h => Or.inr ⟨h, hp⟩),
                     fun hj => hj.elim (fun h => ⟨Or.inl h, h ▸ hx⟩) (fun ⟨h, hp⟩ => ⟨Or.inr h, hp⟩)⟩,
            Finset.card_insert_of_notMem (by simp [hxn])]; omega
      · have hxf : p x = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte]
        rw [show (x :: xs).toFinset.filter (fun i => p i = true) =
              xs.toFinset.filter (fun i => p i = true) by
              ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hj, hp⟩ => ⟨hj.resolve_left (fun h => hx (h ▸ hp)), hp⟩,
                     fun ⟨hj, hp⟩ => ⟨Or.inr hj, hp⟩⟩]
  rw [haux _ (List.nodup_finRange 9) 0, zero_add]; congr 1

lemma popcnt9_eq (s : Nat) : popcnt9 s = (maskToFinset s).card := popcnt_foldl _
lemma popcntU_eq (s : Nat) : popcntU s = (Finset.univ.filter fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ maskToFinset s).card := by
  rw [popcntU, popcnt_foldl]; congr 1; ext i; simp [mem_maskToFinset, and_assoc]
lemma popcntV_eq (s : Nat) : popcntV s = (Finset.univ.filter fun i : Fin 9 => isV i = true ∧ i ∈ maskToFinset s).card := by
  rw [popcntV, popcnt_foldl]; congr 1; ext i; simp [mem_maskToFinset]

lemma hasBit_sub_of_subset {s T : Nat} (hs : s < 512) (hT : T < 512)
    (hsub : ∀ k < 9, hasBit s k = true → hasBit T k = true) :
    s ≤ T ∧ T - s < 512 ∧ ∀ k < 9, hasBit (T - s) k = (hasBit T k && !hasBit s k) := by
  have hgen : ∀ (d a b : Nat), a < 2 ^ d → b < 2 ^ d →
      (∀ k < d, hasBit a k = true → hasBit b k = true) →
      a ≤ b ∧ b - a < 2 ^ d ∧ ∀ k < d, hasBit (b - a) k = (hasBit b k && !hasBit a k) := by
    intro d; induction d with
    | zero => intro a b ha hb _; simp at ha hb; subst ha; subst hb; exact ⟨le_rfl, by omega, fun _ hk => by omega⟩
    | succ d ih =>
      intro a b ha hb hle
      have hba : hasBit (a / 2) = fun k => hasBit a (k + 1) := by
        funext k; simp [hasBit, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hbb : hasBit (b / 2) = fun k => hasBit b (k + 1) := by
        funext k; simp [hasBit, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      obtain ⟨h1, h2, h3⟩ := ih (a / 2) (b / 2) (by rw [Nat.pow_succ] at ha; omega)
        (by rw [Nat.pow_succ] at hb; omega) (fun k hk h => by
          rw [hba] at h; rw [hbb]; exact hle (k + 1) (by omega) h)
      have h0 : a % 2 ≤ b % 2 := by
        have := hle 0 (by omega); simp [hasBit] at this; omega
      refine ⟨by omega, by rw [Nat.pow_succ]; omega, fun k hk => ?_⟩
      cases k with
      | zero =>
        unfold hasBit; simp only [pow_zero, Nat.div_one]
        rw [show (b - a) % 2 = b % 2 - a % 2 by omega]
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha0 | ha0 <;>
          rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb0 | hb0 <;>
          simp [ha0, hb0]
      | succ k =>
        have hq : (b - a) / 2 = b / 2 - a / 2 := by omega
        have hk' := h3 k (by omega)
        simp only [hasBit, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul] at *
        rwa [hq]
  exact hgen 9 s T hs hT hsub

lemma maskToFinset_sub {s T : Nat} (hs : s < 512) (hT : T < 512)
    (hsub : maskToFinset s ⊆ maskToFinset T) :
    maskToFinset (T - s) = maskToFinset T \ maskToFinset s := by
  have hb := (hasBit_sub_of_subset hs hT (fun k hk h => (mem_maskToFinset T ⟨k, hk⟩).mp
    (hsub ((mem_maskToFinset s ⟨k, hk⟩).mpr h)))).2.2
  ext i; simp only [mem_maskToFinset, Finset.mem_sdiff, hb i.val i.isLt]; cases hasBit T i.val <;> cases hasBit s i.val <;> simp

lemma submasksOf_spec : ∀ (bits : List Nat), bits.Nodup →
    ∀ (cur : Nat), cur < 512 → (∀ b ∈ bits, b < 9 ∧ hasBit cur b = false) →
      (submasksOf bits cur).Nodup ∧
      (∀ T ∈ submasksOf bits cur, T < 512 ∧ maskToFinset cur ⊆ maskToFinset T ∧
        ∀ i ∈ maskToFinset T \ maskToFinset cur, i.val ∈ bits) ∧
      (∀ T : Finset (Fin 9), maskToFinset cur ⊆ T → (∀ i ∈ T \ maskToFinset cur, i.val ∈ bits) →
        finsetToMask T ∈ submasksOf bits cur)
  | [], _, cur, hcur, _ => by
    refine ⟨List.nodup_singleton cur, ?_, ?_⟩
    · intro T hT; simp only [submasksOf, List.mem_singleton] at hT; subst hT
      exact ⟨hcur, Finset.Subset.rfl, fun _ h => by simp at h⟩
    · intro T h1 h2
      have heq : T = maskToFinset cur := by
        ext i; constructor
        · intro hi; by_contra hn; exact absurd (h2 i (Finset.mem_sdiff.mpr ⟨hi, hn⟩)) (by simp)
        · exact fun hi => h1 hi
      subst heq; simp [submasksOf, finsetToMask_maskToFinset hcur]
  | b :: bs, hnd, cur, hcur, hall => by
    obtain ⟨hbn, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hblt, hb0⟩ := hall b List.mem_cons_self
    have hall' : ∀ c ∈ bs, c < 9 ∧ hasBit cur c = false := fun c hc => hall c (List.mem_cons_of_mem b hc)
    have hcur2 : cur + 2 ^ b < 512 := by
      have h1 : (cur / 2 ^ b) % 2 = 0 := by simp [hasBit, beq_eq_false_iff_ne] at hb0; omega
      have hpb : 0 < 2 ^ b := Nat.two_pow_pos b
      have hdiv : 2 ^ b * (cur / 2 ^ b) ≤ cur := Nat.mul_div_le cur (2 ^ b)
      have h512 : 512 = 2 ^ b * (2 * 2 ^ (8 - b)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add, show b + 1 + (8 - b) = 9 by omega]
      have : cur / 2 ^ b < 2 * 2 ^ (8 - b) := by nlinarith
      have : cur / 2 ^ b + 1 < 2 * 2 ^ (8 - b) := by omega
      have := Nat.div_add_mod cur (2 ^ b); have := Nat.mod_lt cur hpb
      nlinarith
    have hall2 : ∀ c ∈ bs, c < 9 ∧ hasBit (cur + 2 ^ b) c = false := fun c hc => by
      obtain ⟨hcl, hc0⟩ := hall' c hc
      have hne : c ≠ b := fun h => hbn (h ▸ hc)
      exact ⟨hcl, by rw [hasBit_add_pow hb0]; simp only [hne, ↓reduceIte, hc0]⟩
    obtain ⟨nd1, fw1, bw1⟩ := submasksOf_spec bs hnd' cur hcur hall'
    obtain ⟨nd2, fw2, bw2⟩ := submasksOf_spec bs hnd' (cur + 2 ^ b) hcur2 hall2
    have hm2 : maskToFinset (cur + 2 ^ b) = insert ⟨b, hblt⟩ (maskToFinset cur) := by
      ext i; simp only [mem_maskToFinset, Finset.mem_insert, hasBit_add_pow hb0]
      by_cases h : i = ⟨b, hblt⟩
      · subst h; simp
      · have hv : i.val ≠ b := fun he => h (Fin.ext he)
        simp [h, hv]
    refine ⟨List.nodup_append.mpr ⟨nd1, nd2, fun T hT1 T' hT2 he => by
      subst he
      have hbT : (⟨b, hblt⟩ : Fin 9) ∈ maskToFinset T := (fw2 T hT2).2.1 (by rw [hm2]; simp)
      have hbC : (⟨b, hblt⟩ : Fin 9) ∉ maskToFinset cur := by simp [mem_maskToFinset, hb0]
      exact hbn ((fw1 T hT1).2.2 ⟨b, hblt⟩ (Finset.mem_sdiff.mpr ⟨hbT, hbC⟩))⟩, ?_, ?_⟩
    · intro T hT; rcases List.mem_append.mp hT with h1 | h2
      · obtain ⟨a, c, d⟩ := fw1 T h1
        exact ⟨a, c, fun i hi => List.mem_cons_of_mem b (d i hi)⟩
      · obtain ⟨a, c, d⟩ := fw2 T h2; rw [hm2] at c d
        refine ⟨a, (Finset.subset_insert _ _).trans c, fun i hi => ?_⟩
        by_cases hib : i = ⟨b, hblt⟩
        · subst hib; exact List.mem_cons_self
        · exact List.mem_cons_of_mem b (d i (by simp [Finset.mem_sdiff, hib] at hi ⊢; exact hi))
    · intro T h1 h2; simp only [submasksOf, List.mem_append]
      by_cases hbT : (⟨b, hblt⟩ : Fin 9) ∈ T
      · right; apply bw2 T
        · rw [hm2]; exact Finset.insert_subset hbT h1
        · intro i hi; rw [hm2] at hi
          have hne : i ≠ ⟨b, hblt⟩ := fun h => by simp [h] at hi
          have hm := h2 i (by simp [Finset.mem_sdiff] at hi ⊢; exact ⟨hi.1, hi.2.2⟩)
          rcases List.mem_cons.mp hm with he | hr
          · exact absurd (Fin.ext he) hne
          · exact hr
      · left; apply bw1 T h1; intro i hi
        rcases List.mem_cons.mp (h2 i hi) with he | hr
        · exact absurd ((show i = ⟨b, hblt⟩ from Fin.ext he) ▸ (Finset.mem_sdiff.mp hi).1) hbT
        · exact hr

lemma submasksOf_sum {allowed : List Nat} (hnd : allowed.Nodup) (hlt : ∀ b ∈ allowed, b < 9)
    {s : Nat} (hs : s < 512) (F : Finset (Fin 9) → ℝ)
    (hzero : ∀ T : Finset (Fin 9), maskToFinset s ⊆ T →
      (∃ i ∈ T \ maskToFinset s, i.val ∉ allowed) → F T = 0) :
    ((submasksOf (freeBits allowed s) s).map (fun T => F (maskToFinset T))).sum =
    ∑ T ∈ Finset.univ.filter (fun T => maskToFinset s ⊆ T), F T := by
  set ts := submasksOf (freeBits allowed s) s
  obtain ⟨hnd', hfw, hbw⟩ := submasksOf_spec (freeBits allowed s) (hnd.filter _) s hs
    (fun b hb => by
      simp only [freeBits, List.mem_filter, Bool.not_eq_true'] at hb
      exact ⟨hlt b hb.1, hb.2⟩)
  rw [← List.sum_toFinset _ hnd']
  symm
  refine (Finset.sum_subset (s₁ := Finset.univ.filter fun T => maskToFinset s ⊆ T ∧ ∀ i ∈ T \ maskToFinset s, i.val ∈ allowed)
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT).2.1⟩) ?_).symm.trans ?_
  · intro T hT hnt
    have hsub := (Finset.mem_filter.mp hT).2
    apply hzero T hsub; by_contra hall; push Not at hall
    exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, hall⟩)
  · symm
    refine Finset.sum_bij (fun T _ => maskToFinset T) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT
      obtain ⟨_, h1, h2⟩ := hfw T (List.mem_toFinset.mp hT)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun i hi => (List.mem_filter.mp (h2 i hi)).1⟩
    · intro T1 h1 T2 h2 heq
      rw [← finsetToMask_maskToFinset (hfw T1 (List.mem_toFinset.mp h1)).1,
          ← finsetToMask_maskToFinset (hfw T2 (List.mem_toFinset.mp h2)).1, heq]
    · intro T hT
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hT
      refine ⟨finsetToMask T, List.mem_toFinset.mpr (hbw T h1 fun i hi => ?_), maskToFinset_finsetToMask T⟩
      exact List.mem_filter.mpr ⟨h2 i hi, by
        have hn := (Finset.mem_sdiff.mp hi).2
        simp [mem_maskToFinset] at hn; simp [hn]⟩

noncomputable def coreFhat (cE cD cEc cDc x0 xU xV : ℝ) (S : Finset (Fin 9)) : ℝ :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 9) => S ⊆ T),
    fourierCoeffReal (coreCond (fun i => cE + if isV i then cEc else 0)
      (fun i => cD + if isV i then cDc else 0)) T *
    ∏ j ∈ T \ S, bias3 x0 xU xV j

lemma vec_LED_get {t : Nat} (ht : t < 512) :
    Vec.get L_VEC t = L_LIST.getD t 0 ∧
    Vec.get E_VEC t = eInt t ∧
    Vec.get D_VEC t = dInt t ∧
    Vec.get EC_VEC t = ecInt t ∧
    Vec.get DC_VEC t = dcInt t :=
  ⟨vecOfList_get 0 9 L_LIST ht, edVec_ok ht⟩

lemma permMask_eq {f : Fin 9 → Fin 9} (hinj : Function.Injective f) (S : Finset (Fin 9)) :
    permMask f (finsetToMask S) = finsetToMask (S.image f) := by
  have hbit : ∀ i : Fin 9, hasBit (finsetToMask S) i.val = decide (i ∈ S) := hasBit_finsetToMask S
  have hsum_mask : ∀ (A : Finset (Fin 9)), finsetToMask A = ∑ j ∈ A, 2 ^ j.val := by
    intro A
    have haux : ∀ (k : Nat) (hk : k ≤ 9),
        bitsToNatAux (fun i => decide (i ∈ A)) k hk = ∑ j ∈ A.filter (fun j : Fin 9 => j.val < k), 2 ^ j.val := by
      intro k; induction k with
      | zero => intro _; simp [bitsToNatAux]
      | succ k ih =>
        intro hk; simp only [bitsToNatAux, ih (by omega)]
        set jk : Fin 9 := ⟨k, hk⟩
        by_cases hjk : jk ∈ A
        · simp only [hjk, decide_true, ↓reduceIte]
          rw [show A.filter (fun j : Fin 9 => j.val < k + 1) =
                insert jk (A.filter (fun j : Fin 9 => j.val < k)) by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert, jk]
                constructor
                · rintro ⟨h1, h2⟩; by_cases he : j.val = k
                  · exact Or.inl (Fin.ext he)
                  · exact Or.inr ⟨h1, by omega⟩
                · rintro (rfl | ⟨h1, h2⟩)
                  · exact ⟨hjk, Nat.lt_succ_self k⟩
                  · exact ⟨h1, by omega⟩,
              Finset.sum_insert (by simp [jk])]; dsimp only [jk]; omega
        · simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          congr 1; ext j; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
            by_contra hg; exact hjk ((show jk = j from Fin.ext (by dsimp [jk]; omega)).symm ▸ h1)
    exact (haux 9 le_rfl).trans (by congr 1; ext j; simp)
  have hfold : ∀ (l : List (Fin 9)), l.Nodup → ∀ (a : Nat),
      l.foldl (fun acc i => if decide (i ∈ S) then acc + 2 ^ (f i).val else acc) a =
      a + ∑ i ∈ l.toFinset.filter (fun i => i ∈ S), 2 ^ (f i).val := by
    intro l; induction l with
    | nil => intro _ a; simp
    | cons x xs ih =>
      intro hnd a; obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih hnd']
      by_cases hx : x ∈ S
      · simp only [hx, decide_true, ↓reduceIte]
        rw [show (x :: xs).toFinset.filter (· ∈ S) =
              insert x (xs.toFinset.filter (· ∈ S)) by
              ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hj, hp⟩ => hj.elim Or.inl (fun h => Or.inr ⟨h, hp⟩),
                     fun hj => hj.elim (fun h => ⟨Or.inl h, h ▸ hx⟩) (fun ⟨h, hp⟩ => ⟨Or.inr h, hp⟩)⟩,
            Finset.sum_insert (by simp [hxn])]; omega
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [show (x :: xs).toFinset.filter (· ∈ S) =
              xs.toFinset.filter (· ∈ S) by
              ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hj, hp⟩ => ⟨hj.resolve_left (fun h => hx (h ▸ hp)), hp⟩,
                     fun ⟨hj, hp⟩ => ⟨Or.inr hj, hp⟩⟩]
  unfold permMask; simp_rw [hbit]; rw [hfold _ (List.nodup_finRange 9) 0, zero_add, hsum_mask,
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  congr 1; ext i; simp

lemma d4Fun_inj {k : Nat} (hk : k < 8) : Function.Injective (d4Fun k) := by
  have hc := List.all_eq_true.mp d4_bij_check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  intro a b hab
  have hnd := hc.1.1
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange 9)] at hnd
  exact hnd a (List.mem_finRange a) b (List.mem_finRange b) hab

lemma d4Fun_preserves {k : Nat} (hk : k < 8) :
    d4Fun k 0 = 0 ∧ ∀ i : Fin 9, isV (d4Fun k i) = isV i := by
  have hc := List.all_eq_true.mp d4_bij_check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.2, fun i => beq_iff_eq.mp (List.all_eq_true.mp hc.2 i (List.mem_finRange i))⟩

lemma transFun_inj {dr dc : Nat} (hdr : dr < 3) (hdc : dc < 3) : Function.Injective (transFun dr dc) := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp trans_bij_check dr (List.mem_range.mpr hdr))
    dc (List.mem_range.mpr hdc)
  have hnd : ((List.finRange 9).map (transFun dr dc)).Nodup := of_decide_eq_true hc
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange 9)] at hnd
  intro a b hab; exact hnd a (List.mem_finRange a) b (List.mem_finRange b) hab

lemma g72Fun_inj {g : Nat} (hg : g < 72) : Function.Injective (g72Fun g) :=
  (transFun_inj (by omega) (by omega)).comp (d4Fun_inj (by omega))

lemma coreCond_fourier_d4 {k : Nat} (hk : k < 8) (cE cD cEc cDc : ℝ) (S : Finset (Fin 9)) :
    fourierCoeffReal (coreCond (fun i => cE + if isV i then cEc else 0)
      (fun i => cD + if isV i then cDc else 0)) (S.image (d4Fun k)) =
    fourierCoeffReal (coreCond (fun i => cE + if isV i then cEc else 0)
      (fun i => cD + if isV i then cDc else 0)) S := by
  rw [coreCond_fourier, coreCond_fourier, ← permMask_eq (d4Fun_inj hk)]
  have hi := invCheck_ok; unfold invCheck at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
  have hck := List.all_eq_true.mp (List.all_eq_true.mp hi.1 k (List.mem_range.mpr hk))
    (finsetToMask S) (List.mem_range.mpr (finsetToMask_lt S))
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  have hs := vec_LED_get (finsetToMask_lt S)
  have hns_lt : permMask (d4Fun k) (finsetToMask S) < 512 := by
    rw [permMask_eq (d4Fun_inj hk)]; exact finsetToMask_lt _
  have hns := vec_LED_get hns_lt
  rw [← hns.1, ← hns.2.1, ← hns.2.2.1, ← hns.2.2.2.1, ← hns.2.2.2.2,
      ← hs.1, ← hs.2.1, ← hs.2.2.1, ← hs.2.2.2.1, ← hs.2.2.2.2]
  rw [hck.1.1.1.1, hck.1.1.1.2, hck.1.1.2, hck.1.2, hck.2]

lemma coreCond_fourier_g72 {g : Nat} (hg : g < 72) (cE cD : ℝ) (S : Finset (Fin 9)) :
    fourierCoeffReal (coreCond (fun i => cE + if isV i then (0 : ℝ) else 0)
      (fun i => cD + if isV i then (0 : ℝ) else 0)) (S.image (g72Fun g)) =
    fourierCoeffReal (coreCond (fun i => cE + if isV i then (0 : ℝ) else 0)
      (fun i => cD + if isV i then (0 : ℝ) else 0)) S := by
  have himg : S.image (g72Fun g) = (S.image (d4Fun (g % 8))).image (transFun (g / 24) ((g % 24) / 8)) := by
    ext i; simp [g72Fun]
  rw [himg, coreCond_fourier, coreCond_fourier, ← permMask_eq (transFun_inj (by omega) (by omega))]
  set s1 := finsetToMask (S.image (d4Fun (g % 8)))
  have hi := invCheck_ok; unfold invCheck at hi; dsimp only at hi; simp only [Bool.and_eq_true] at hi
  have hck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hi.2
    (g / 24) (List.mem_range.mpr (by omega))) ((g % 24) / 8) (List.mem_range.mpr (by omega)))
    s1 (List.mem_range.mpr (finsetToMask_lt _))
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  have h1 := vec_LED_get (finsetToMask_lt (S.image (d4Fun (g % 8))))
  have hns_lt : permMask (transFun (g / 24) ((g % 24) / 8)) s1 < 512 := by
    rw [permMask_eq (transFun_inj (by omega) (by omega))]; exact finsetToMask_lt _
  have h2 := vec_LED_get hns_lt
  have htr : (L_LIST.getD (permMask (transFun (g / 24) ((g % 24) / 8)) s1) 0 : ℝ) = (L_LIST.getD s1 0 : ℝ) ∧
      (eInt (permMask (transFun (g / 24) ((g % 24) / 8)) s1) : ℝ) = (eInt s1 : ℝ) ∧
      (dInt (permMask (transFun (g / 24) ((g % 24) / 8)) s1) : ℝ) = (dInt s1 : ℝ) := by
    exact ⟨by exact_mod_cast (h2.1.symm.trans (hck.1.1.trans h1.1)),
           by exact_mod_cast (h2.2.1.symm.trans (hck.1.2.trans h1.2.1)),
           by exact_mod_cast (h2.2.2.1.symm.trans (hck.2.trans h1.2.2.1))⟩
  have hd4 := coreCond_fourier_d4 (k := g % 8) (by omega) cE cD 0 0 S
  rw [coreCond_fourier, coreCond_fourier] at hd4
  rw [htr.1, htr.2.1, htr.2.2]
  simp only [zero_mul, add_zero] at hd4 ⊢
  exact hd4

lemma coreFhat_image_inv {f : Fin 9 → Fin 9} (hinj : Function.Injective f)
    {cE cD cEc cDc x0 xU xV : ℝ}
    (hf : ∀ T : Finset (Fin 9),
      fourierCoeffReal (coreCond (fun i => cE + if isV i then cEc else 0)
        (fun i => cD + if isV i then cDc else 0)) (T.image f) =
      fourierCoeffReal (coreCond (fun i => cE + if isV i then cEc else 0)
        (fun i => cD + if isV i then cDc else 0)) T)
    (hx : ∀ i : Fin 9, bias3 x0 xU xV (f i) = bias3 x0 xU xV i)
    (S : Finset (Fin 9)) :
    coreFhat cE cD cEc cDc x0 xU xV (S.image f) = coreFhat cE cD cEc cDc x0 xU xV S := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  let e : Fin 9 ≃ Fin 9 := Equiv.ofBijective f hbij
  unfold coreFhat; symm
  refine Finset.sum_bij (fun T _ => T.image f) ?_ ?_ ?_ ?_
  · intro T hT; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.image_subset_image (Finset.mem_filter.mp hT).2⟩
  · intro T1 _ T2 _ he; exact Finset.image_injective hinj he
  · intro T hT
    refine ⟨T.image e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i hi; exact Finset.mem_image.mpr ⟨f i, (Finset.mem_filter.mp hT).2 (Finset.mem_image_of_mem f hi), e.symm_apply_apply i⟩
    · ext j; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa only [show f (e.symm y) = y from e.apply_symm_apply y] using hy
      · intro hj; exact ⟨e.symm j, ⟨j, hj, rfl⟩, e.apply_symm_apply j⟩
  · intro T _
    have hsdiff : (T.image f) \ (S.image f) = (T \ S).image f := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hn⟩; exact ⟨a, ⟨ha, fun haS => hn ⟨a, haS, rfl⟩⟩, rfl⟩
      · rintro ⟨a, ⟨haT, haS⟩, rfl⟩; exact ⟨⟨a, haT, rfl⟩, fun ⟨b, hbS, hba⟩ => haS (hinj hba ▸ hbS)⟩
    rw [hf T, hsdiff, Finset.prod_image (fun _ _ _ _ h => hinj h)]
    congr 1; exact Finset.prod_congr rfl (fun j _ => (hx j).symm)

lemma coreFhat_d4 {k : Nat} (hk : k < 8) (cE cD cEc cDc x0 xU xV : ℝ) (S : Finset (Fin 9)) :
    coreFhat cE cD cEc cDc x0 xU xV (S.image (d4Fun k)) = coreFhat cE cD cEc cDc x0 xU xV S :=
  coreFhat_image_inv (d4Fun_inj hk) (coreCond_fourier_d4 hk _ _ _ _) (fun i => by
    obtain ⟨h0, hV⟩ := d4Fun_preserves hk
    unfold bias3; by_cases hi : i = 0
    · subst hi; simp [h0]
    · have hni : d4Fun k i ≠ 0 := fun h => hi (d4Fun_inj hk (h.trans h0.symm))
      simp [hi, hni, hV i]) S

lemma coreFhat_g72 {g : Nat} (hg : g < 72) (cE cD x : ℝ) (S : Finset (Fin 9)) :
    coreFhat cE cD 0 0 x x x (S.image (g72Fun g)) = coreFhat cE cD 0 0 x x x S :=
  coreFhat_image_inv (g72Fun_inj hg) (coreCond_fourier_g72 hg _ _) (fun i => by simp [bias3]) S

lemma sum_ne_empty_orbits {α : Type*} (orbs : List (Nat × Nat × α)) (repVec : Vec Nat 9)
    (F : Finset (Fin 9) → ℝ)
    (hnd : (orbs.map Prod.fst).Nodup)
    (hinv : ∀ s : Nat, 1 ≤ s → s < 512 →
      let r := Vec.get repVec s
      F (maskToFinset s) = F (maskToFinset r) ∧ ∃ o ∈ orbs, o.1 = r)
    (hcnt : ∀ o ∈ orbs, o.1 < 512 ∧
      o.2.1 = (List.range 511).foldl (fun acc s0 => if Vec.get repVec (s0 + 1) == o.1 then acc + 1 else acc) 0) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, F S =
    (orbs.map fun o => (o.2.1 : ℝ) * F (maskToFinset o.1)).sum := by
  have hr_sum : ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, F S =
      ∑ s0 ∈ Finset.range 511, F (maskToFinset (s0 + 1)) := by
    refine Finset.sum_bij (fun S _ => finsetToMask S - 1) ?_ ?_ ?_ ?_
    · intro S hS
      have hne : finsetToMask S ≠ 0 := fun h0 => (Finset.mem_erase.mp hS).1
        (by rw [← maskToFinset_finsetToMask S, h0, maskToFinset_0])
      exact Finset.mem_range.mpr (by have := finsetToMask_lt S; omega)
    · intro S1 h1 S2 h2 he
      have n1 : finsetToMask S1 ≠ 0 := fun h0 => (Finset.mem_erase.mp h1).1
        (by rw [← maskToFinset_finsetToMask S1, h0, maskToFinset_0])
      have n2 : finsetToMask S2 ≠ 0 := fun h0 => (Finset.mem_erase.mp h2).1
        (by rw [← maskToFinset_finsetToMask S2, h0, maskToFinset_0])
      rw [← maskToFinset_finsetToMask S1, ← maskToFinset_finsetToMask S2, show finsetToMask S1 = finsetToMask S2 by omega]
    · intro s0 hs0
      have hlt : s0 + 1 < 512 := by have := Finset.mem_range.mp hs0; omega
      refine ⟨maskToFinset (s0 + 1), Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ _⟩,
        by rw [finsetToMask_maskToFinset hlt]; omega⟩
      have := congrArg finsetToMask h0; rw [finsetToMask_maskToFinset hlt, finsetToMask_empty] at this; omega
    · intro S hS
      have hne : finsetToMask S ≠ 0 := fun h0 => (Finset.mem_erase.mp hS).1
        (by rw [← maskToFinset_finsetToMask S, h0, maskToFinset_0])
      rw [show finsetToMask S - 1 + 1 = finsetToMask S by omega, maskToFinset_finsetToMask]
  rw [hr_sum, ← Finset.sum_fiberwise_of_maps_to (t := (orbs.map Prod.fst).toFinset)
      (g := fun s0 => Vec.get repVec (s0 + 1)) (fun s0 hs0 => by
        obtain ⟨_, o, ho, hr⟩ := hinv (s0 + 1) (by omega) (by have := Finset.mem_range.mp hs0; omega)
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨o, ho, hr⟩))]
  rw [List.sum_toFinset _ hnd, List.map_map]
  have hfold_cnt : ∀ (r : Nat) (k : Nat),
      (List.range k).foldl (fun acc s0 => if Vec.get repVec (s0 + 1) == r then acc + 1 else acc) 0 =
      ((Finset.range k).filter (fun s0 => Vec.get repVec (s0 + 1) = r)).card := by
    intro r k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          Finset.range_add_one, Finset.filter_insert]
      by_cases h : Vec.get repVec (k + 1) = r
      · simp [h, Finset.card_insert_of_notMem, Nat.add_comm]
      · simp [h]
  have hmap : List.map ((fun r => ∑ s0 ∈ (Finset.range 511).filter (fun s0 => Vec.get repVec (s0 + 1) = r),
        F (maskToFinset (s0 + 1))) ∘ Prod.fst) orbs =
      List.map (fun o => (o.2.1 : ℝ) * F (maskToFinset o.1)) orbs := by
    apply List.map_congr_left; intro o ho
    simp only [Function.comp_apply]
    have hpt : ∀ s0 ∈ (Finset.range 511).filter (fun s0 => Vec.get repVec (s0 + 1) = o.1),
        F (maskToFinset (s0 + 1)) = F (maskToFinset o.1) := by
      intro s0 hs0
      obtain ⟨hr, he⟩ := Finset.mem_filter.mp hs0
      have hi := (hinv (s0 + 1) (by omega) (by have := Finset.mem_range.mp hr; omega)).1
      rwa [he] at hi
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, ← hfold_cnt o.1 511, ← (hcnt o ho).2]
  rw [hmap]

lemma entTerm_sqrt_mul {w : ℝ} (hw : 0 < w) (f : ℝ) :
    entTerm (Real.sqrt w * f) = w * (entTerm f - f ^ 2 * (Real.log w / Real.log 2)) := by
  rw [entTerm_eq_entH, mul_pow, Real.sq_sqrt hw.le, entH_mul hw.le (sq_nonneg f),
      entTerm_eq_entH]
  simp only [entH, hw.ne', ↓reduceIte]; ring

lemma sqrt_prod_var (S : Finset (Fin 9)) (x : Fin 9 → ℝ) (hx : ValidBias x) :
    (∏ j ∈ S, Real.sqrt (1 - x j ^ 2)) = Real.sqrt (∏ j ∈ S, (1 - x j ^ 2)) :=
  (Real.sqrt_prod S (fun j _ => (validBias_var_pos hx j).le)).symm

lemma sum_ne_empty_g72 (cE cD : ℝ) {x : ℝ} (hx : |x| < 1) :
    let K := coreCond (fun _ => cE) (fun _ => cD)
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB (fun _ => x) K S) =
    (G72_ORBS.map fun (r, mult, sz, _) =>
      let w := (1 - x ^ 2) ^ sz
      let f := coreFhat cE cD 0 0 x x x (maskToFinset r)
      (mult : ℝ) * (w * (entTerm f - f ^ 2 * (Real.log w / Real.log 2)))).sum := by
  intro K
  have hKeq : K = coreCond (fun i => cE + if isV i then (0 : ℝ) else 0)
      (fun i => cD + if isV i then (0 : ℝ) else 0) := by unfold K; simp
  have hbx : (fun _ : Fin 9 => x) = bias3 x x x := by funext i; simp [bias3]
  have hvb : ValidBias (bias3 x x x) := fun _ => by simp [bias3, hx]
  have hv : 0 < 1 - x ^ 2 := by have := abs_lt.mp hx; nlinarith
  have hoc := orbitsCheck_ok
  unfold orbitsCheck at hoc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoc
  set r72 := Vec.ofList 0 9 REP72_LIST
  set g72 := Vec.ofList 0 9 G72_OF_LIST
  have hterm : ∀ S : Finset (Fin 9), entTerm (fhatB (fun _ => x) K S) =
      (1 - x ^ 2) ^ S.card * (entTerm (coreFhat cE cD 0 0 x x x S) -
        (coreFhat cE cD 0 0 x x x S) ^ 2 * (Real.log ((1 - x ^ 2) ^ S.card) / Real.log 2)) := by
    intro S; rw [hbx, hKeq, fhatB_eq_uniform_shift hvb, sqrt_prod_var S _ hvb]
    have hp : ∏ j ∈ S, (1 - bias3 x x x j ^ 2) = (1 - x ^ 2) ^ S.card := by simp [bias3]
    rw [hp]; exact entTerm_sqrt_mul (pow_pos hv S.card) _
  rw [sum_ne_empty_orbits (α := Nat × Nat) G72_ORBS r72 (fun S => entTerm (fhatB (fun _ => x) K S))
      hoc.1.1.1.1.1 ?_ ?_]
  · congr 1; apply List.map_congr_left; rintro ⟨r, mult, sz, ki⟩ ho
    have hco := List.all_eq_true.mp hoc.1.1.2 (r, mult, sz, ki) ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    rw [hterm, ← popcnt9_eq r, ← beq_iff_eq.mp hco.1.2]
  · intro s hs1 hs2
    have hcs := List.all_eq_true.mp hoc.1.1.1.2 (s - 1) (List.mem_range.mpr (by omega))
    rw [show s - 1 + 1 = s by omega] at hcs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hcs
    obtain ⟨⟨hg, hp⟩, o, ho, hor⟩ := hcs
    have hco := List.all_eq_true.mp hoc.1.1.2 o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    have hr_lt : Vec.get r72 s < 512 := hor ▸ hco.1.1.1
    have hms : maskToFinset s = (maskToFinset (Vec.get r72 s)).image (g72Fun (Vec.get g72 s)) := by
      have := permMask_eq (g72Fun_inj hg) (maskToFinset (Vec.get r72 s))
      rw [finsetToMask_maskToFinset hr_lt, hp] at this
      rw [← maskToFinset_finsetToMask ((maskToFinset _).image _), ← this]
    refine ⟨?_, o, ho, hor⟩
    rw [hterm, hterm, hms, Finset.card_image_of_injective _ (g72Fun_inj hg), coreFhat_g72 hg cE cD x]
  · intro o ho
    have hco := List.all_eq_true.mp hoc.1.1.2 o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    exact ⟨hco.1.1.1, beq_iff_eq.mp hco.2⟩

lemma base_H0_g72 (m : ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅,
      entTerm (fhatB (fun _ => 0) (coreCond (fun _ => 0) (fun _ => m)) S) =
    (G72_ORBS.map fun (r, mult, _, _) =>
      (mult : ℝ) * entTerm ((((Vec.get L_VEC r : Int) : ℝ) + m * ((Vec.get D_VEC r : Int) : ℝ)) / 256)).sum := by
  rw [sum_ne_empty_g72 0 m (by norm_num)]
  have hoc := orbitsCheck_ok
  unfold orbitsCheck at hoc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoc
  congr 1; apply List.map_congr_left; rintro ⟨r, mult, sz, ki⟩ ho
  have hr_lt : r < 512 := by
    have := List.all_eq_true.mp hoc.1.1.2 (r, mult, sz, ki) ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1
  have hcf : coreFhat 0 m 0 0 0 0 0 (maskToFinset r) =
      (((Vec.get L_VEC r : Int) : ℝ) + m * ((Vec.get D_VEC r : Int) : ℝ)) / 256 := by
    unfold coreFhat
    rw [Finset.sum_eq_single (maskToFinset r)]
    · rw [Finset.sdiff_self, Finset.prod_empty, mul_one, coreCond_fourier,
          finsetToMask_maskToFinset hr_lt]
      obtain ⟨hL, _, hD, _, _⟩ := vec_LED_get hr_lt
      rw [hL, hD]; ring
    · intro T hT hne
      have hss : maskToFinset r ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.mem_filter.mp hT).2, hne.symm⟩
      obtain ⟨j, hjT, hjr⟩ := Finset.exists_of_ssubset hss
      rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hjT, hjr⟩) (by simp [bias3]), mul_zero]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl⟩) h
  dsimp only; rw [hcf]; norm_num

lemma prod_var_bias3 (x0 xU xV : ℝ) (S : Finset (Fin 9)) :
    ∏ j ∈ S, (1 - bias3 x0 xU xV j ^ 2) =
      (1 - x0 ^ 2) ^ (finsetToMask S % 2) *
      (1 - xU ^ 2) ^ (Finset.univ.filter fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ S).card *
      (1 - xV ^ 2) ^ (Finset.univ.filter fun i : Fin 9 => isV i = true ∧ i ∈ S).card := by
  have hbit0 : finsetToMask S % 2 = if (0 : Fin 9) ∈ S then 1 else 0 := by
    have := hasBit_finsetToMask S 0; simp only [hasBit, Fin.val_zero, pow_zero, Nat.div_one] at this
    by_cases h0 : (0 : Fin 9) ∈ S <;> simp [h0] at this ⊢ <;> omega
  have hsplit : ∀ j ∈ S, (1 - bias3 x0 xU xV j ^ 2) =
      (if j = 0 then 1 - x0 ^ 2 else 1) *
      (if j ≠ 0 ∧ isV j = false then 1 - xU ^ 2 else 1) *
      (if isV j = true then 1 - xV ^ 2 else 1) := by
    intro j _; unfold bias3; by_cases h0 : j = 0
    · subst h0; simp [isV]
    · cases isV j <;> simp [h0]
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, hbit0]
  have h1 : (S.filter (· = (0 : Fin 9))).card = if (0 : Fin 9) ∈ S then 1 else 0 := by
    by_cases h0 : (0 : Fin 9) ∈ S
    · have : S.filter (· = 0) = {0} := by ext j; simp; rintro rfl; exact h0
      simp [h0, this]
    · have : S.filter (· = 0) = ∅ := by ext j; simp; rintro h rfl; exact h0 h
      simp [h0, this]
  have h2 : S.filter (fun j => j ≠ 0 ∧ isV j = false) =
      Finset.univ.filter (fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ S) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩
  have h3 : S.filter (fun j => isV j = true) =
      Finset.univ.filter (fun i : Fin 9 => isV i = true ∧ i ∈ S) := by
    ext j; simp [and_comm]
  rw [h1, h2, h3]

lemma sum_ne_empty_d4 (cE cD cEc cDc : ℝ) {x0 xU xV : ℝ}
    (hx0 : |x0| < 1) (hxU : |xU| < 1) (hxV : |xV| < 1) :
    let K := coreCond (fun i => cE + if isV i then cEc else 0) (fun i => cD + if isV i then cDc else 0)
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB (bias3 x0 xU xV) K S) =
    (D4_ORBS.map fun (r, mult, h0, nU, nV, _) =>
      let w := (1 - x0 ^ 2) ^ h0 * (1 - xU ^ 2) ^ nU * (1 - xV ^ 2) ^ nV
      let f := coreFhat cE cD cEc cDc x0 xU xV (maskToFinset r)
      (mult : ℝ) * (w * (entTerm f - f ^ 2 * (Real.log w / Real.log 2)))).sum := by
  intro K
  have hvb : ValidBias (bias3 x0 xU xV) := fun i => by unfold bias3; split; exact hx0; split; exact hxV; exact hxU
  have hv0 : 0 < 1 - x0 ^ 2 := by have := abs_lt.mp hx0; nlinarith
  have hvU : 0 < 1 - xU ^ 2 := by have := abs_lt.mp hxU; nlinarith
  have hvV : 0 < 1 - xV ^ 2 := by have := abs_lt.mp hxV; nlinarith
  have hoc := orbitsCheck_ok; unfold orbitsCheck at hoc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hoc
  set r8 := Vec.ofList 0 9 REP8_LIST
  set g8 := Vec.ofList 0 9 G8_OF_LIST
  have hterm : ∀ S : Finset (Fin 9), entTerm (fhatB (bias3 x0 xU xV) K S) =
      (∏ j ∈ S, (1 - bias3 x0 xU xV j ^ 2)) * (entTerm (coreFhat cE cD cEc cDc x0 xU xV S) -
        (coreFhat cE cD cEc cDc x0 xU xV S) ^ 2 * (Real.log (∏ j ∈ S, (1 - bias3 x0 xU xV j ^ 2)) / Real.log 2)) := by
    intro S; rw [fhatB_eq_uniform_shift hvb, sqrt_prod_var S _ hvb]
    exact entTerm_sqrt_mul (Finset.prod_pos fun j _ => validBias_var_pos hvb j) _
  rw [sum_ne_empty_orbits (α := Nat × Nat × Nat × Nat) D4_ORBS r8
      (fun S => entTerm (fhatB (bias3 x0 xU xV) K S)) hoc.1.1.1.1.2 ?_ ?_]
  · congr 1; apply List.map_congr_left; rintro ⟨r, mult, h0, nU, nV, ki⟩ ho
    have hco := List.all_eq_true.mp hoc.2 (r, mult, h0, nU, nV, ki) ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    dsimp only
    rw [hterm, prod_var_bias3, finsetToMask_maskToFinset hco.1.1.1.1.1,
        ← popcntU_eq r, ← popcntV_eq r, ← beq_iff_eq.mp hco.1.1.1.2,
        ← beq_iff_eq.mp hco.1.1.2, ← beq_iff_eq.mp hco.1.2]
  · intro s hs1 hs2
    have hcs := List.all_eq_true.mp hoc.1.2 (s - 1) (List.mem_range.mpr (by omega))
    rw [show s - 1 + 1 = s by omega] at hcs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hcs
    obtain ⟨⟨hk, hp⟩, o, ho, hor⟩ := hcs
    have hco := List.all_eq_true.mp hoc.2 o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    have hr_lt : Vec.get r8 s < 512 := hor ▸ hco.1.1.1.1.1
    have hms : maskToFinset s = (maskToFinset (Vec.get r8 s)).image (d4Fun (Vec.get g8 s)) := by
      have := permMask_eq (d4Fun_inj hk) (maskToFinset (Vec.get r8 s))
      rw [finsetToMask_maskToFinset hr_lt, hp] at this
      rw [← maskToFinset_finsetToMask ((maskToFinset _).image _), ← this]
    refine ⟨?_, o, ho, hor⟩
    have hpe : ∏ j ∈ (maskToFinset (Vec.get r8 s)).image (d4Fun (Vec.get g8 s)), (1 - bias3 x0 xU xV j ^ 2) =
        ∏ j ∈ maskToFinset (Vec.get r8 s), (1 - bias3 x0 xU xV j ^ 2) := by
      rw [Finset.prod_image (fun _ _ _ _ h => d4Fun_inj hk h)]
      apply Finset.prod_congr rfl; intro j _
      obtain ⟨hz, hV⟩ := d4Fun_preserves hk
      unfold bias3; by_cases hj : j = 0
      · subst hj; simp [hz]
      · have hnj : d4Fun (Vec.get g8 s) j ≠ 0 := fun h => hj (d4Fun_inj hk (h.trans hz.symm))
        simp [hj, hnj, hV j]
    rw [hterm, hterm, hms, hpe, coreFhat_d4 hk]
  · intro o ho
    have hco := List.all_eq_true.mp hoc.2 o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hco
    exact ⟨hco.1.1.1.1.1, beq_iff_eq.mp hco.2⟩

lemma prod_bias3_const (x : ℝ) (D : Finset (Fin 9)) :
    ∏ j ∈ D, bias3 x x x j = x ^ D.card := by simp [bias3]

lemma prod_bias3_v0 (x0 xU : ℝ) (D : Finset (Fin 9)) (hnoV : ∀ j ∈ D, isV j = false) :
    ∏ j ∈ D, bias3 x0 xU 0 j = x0 ^ (finsetToMask D % 2) *
      xU ^ (Finset.univ.filter fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ D).card := by
  have hbit0 : finsetToMask D % 2 = if (0 : Fin 9) ∈ D then 1 else 0 := by
    have := hasBit_finsetToMask D 0; simp only [hasBit, Fin.val_zero, pow_zero, Nat.div_one] at this
    by_cases h0 : (0 : Fin 9) ∈ D <;> simp [h0] at this ⊢ <;> omega
  have hsp : ∀ j ∈ D, bias3 x0 xU 0 j = (if j = 0 then x0 else 1) * (if j ≠ 0 ∧ isV j = false then xU else 1) := by
    intro j hj; unfold bias3; by_cases h0 : j = 0
    · subst h0; simp
    · simp [h0, hnoV j hj]
  rw [Finset.prod_congr rfl hsp, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one, hbit0]
  have h1 : (D.filter (· = (0 : Fin 9))).card = if (0 : Fin 9) ∈ D then 1 else 0 := by
    by_cases h0 : (0 : Fin 9) ∈ D
    · have : D.filter (· = 0) = {0} := by ext j; simp; rintro rfl; exact h0
      simp [h0, this]
    · have : D.filter (· = 0) = ∅ := by ext j; simp; rintro h rfl; exact h0 h
      simp [h0, this]
  have h2 : D.filter (fun j => j ≠ 0 ∧ isV j = false) =
      Finset.univ.filter (fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ D) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩
  rw [h1, h2]

lemma prod_bias3_z (xb : ℝ) (D : Finset (Fin 9)) (hno0 : (0 : Fin 9) ∉ D) :
    ∏ j ∈ D, bias3 0 xb (-xb) j =
      ((if (Finset.univ.filter fun i : Fin 9 => isV i = true ∧ i ∈ D).card % 2 == 1 then (-1 : Int) else 1) : ℝ) *
      xb ^ ((Finset.univ.filter fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ D).card +
            (Finset.univ.filter fun i : Fin 9 => isV i = true ∧ i ∈ D).card) := by
  set nU := (Finset.univ.filter fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ D).card
  set nV := (Finset.univ.filter fun i : Fin 9 => isV i = true ∧ i ∈ D).card
  have hsp : ∀ j ∈ D, bias3 0 xb (-xb) j = (if isV j = true then (-1 : ℝ) else 1) * xb := by
    intro j hj; have hne : j ≠ 0 := fun h => hno0 (h ▸ hj)
    unfold bias3; cases isV j <;> simp [hne]
  have hcard : D.card = nU + nV := by
    have hu : D = (Finset.univ.filter fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ D) ∪
                  (Finset.univ.filter fun i : Fin 9 => isV i = true ∧ i ∈ D) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; cases hV : isV j
        · exact Or.inl ⟨fun h => hno0 (h ▸ hj), rfl, hj⟩
        · exact Or.inr ⟨rfl, hj⟩
      · rintro (⟨_, _, hj⟩ | ⟨_, hj⟩) <;> exact hj
    rw [hu, Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; rw [h1.2.1] at h2; exact absurd h2.1 (by decide))]
  rw [Finset.prod_congr rfl hsp, Finset.prod_mul_distrib, Finset.prod_const, hcard,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  have hfe : D.filter (fun j => isV j = true) = Finset.univ.filter (fun i : Fin 9 => isV i = true ∧ i ∈ D) := by
    ext j; simp [and_comm]
  rw [hfe]
  change (-1 : ℝ) ^ nV = _
  rcases Nat.even_or_odd nV with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : nV % 2 = 0 := by omega
    rw [hm]; simp only [show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hk, show k + k = 2 * k by omega, pow_mul]; norm_num
  · have hm : nV % 2 = 1 := by omega
    rw [hm]; simp only [beq_self_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
    rw [hk, pow_succ, pow_mul]; norm_num

lemma rowLED_sound {s : Nat} (hs : s < 512) {row : RowLED}
    (hck : checkRowLED L_VEC E_VEC D_VEC s row = true) (cE cD x : ℝ) :
    coreFhat cE cD 0 0 x x x (maskToFinset s) =
      ((row.map fun e => (e.2.1 : ℝ) * x ^ e.1).sum +
       cE * (row.map fun e => (e.2.2.1 : ℝ) * x ^ e.1).sum +
       cD * (row.map fun e => (e.2.2.2 : ℝ) * x ^ e.1).sum) / 256 := by
  unfold checkRowLED at hck; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨hrow_lt, heq⟩ := hck
  set ts := submasksOf (freeBits ALL9 s) s
  have hts_spec := submasksOf_spec (freeBits ALL9 s) ((by decide : ALL9.Nodup).filter _) s hs
    (fun b hb => by simp only [freeBits, List.mem_filter, Bool.not_eq_true', ALL9, List.mem_cons, List.not_mem_nil, or_false] at hb; exact ⟨by omega, hb.2⟩)
  have hts_lt : ∀ T ∈ ts, popcnt9 (T - s) < 10 := fun T _ => by
    rw [popcnt9_eq]; exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by decide))
  have eL := congrArg (fun p => p.1) heq
  have eE := congrArg (fun p => p.2.1) heq
  have eD := congrArg (fun p => p.2.2) heq
  have f3 : ∀ {α : Type} (l : List α) (i : α → Nat) (v1 v2 v3 : α → Int) (a1 a2 a3 : List Int),
      let r := l.foldl (fun p a => (addBin (i a) (v1 a) p.1, addBin (i a) (v2 a) p.2.1, addBin (i a) (v3 a) p.2.2)) (a1, a2, a3)
      r.1 = l.foldl (fun a x => addBin (i x) (v1 x) a) a1 ∧
      r.2.1 = l.foldl (fun a x => addBin (i x) (v2 x) a) a2 ∧
      r.2.2 = l.foldl (fun a x => addBin (i x) (v3 x) a) a3 := by
    intro α l i v1 v2 v3 a1 a2 a3
    have p1 := foldl_pair (fun a x => addBin (i x) (v1 x) a)
      (fun q x => (addBin (i x) (v2 x) q.1, addBin (i x) (v3 x) q.2)) l a1 (a2, a3)
    have p2 := foldl_pair (fun a x => addBin (i x) (v2 x) a)
      (fun a x => addBin (i x) (v3 x) a) l a2 a3
    exact ⟨p1.1, p1.2 ▸ p2.1, p1.2 ▸ p2.2⟩
  obtain ⟨t1, t2, t3⟩ := f3 ts (fun T => popcnt9 (T - s)) (Vec.get L_VEC) (Vec.get E_VEC) (Vec.get D_VEC) _ _ _
  obtain ⟨r1, r2, r3⟩ := f3 row (fun e => e.1) (fun e => e.2.1) (fun e => e.2.2.1) (fun e => e.2.2.2) _ _ _
  rw [t1, r1] at eL; rw [t2, r2] at eE; rw [t3, r3] at eD
  have dL := dotList_eq_of_foldl 10 (fun d => x ^ d) _ _ _ _ _ _ hts_lt hrow_lt eL
  have dE := dotList_eq_of_foldl 10 (fun d => x ^ d) _ _ _ _ _ _ hts_lt hrow_lt eE
  have dD := dotList_eq_of_foldl 10 (fun d => x ^ d) _ _ _ _ _ _ hts_lt hrow_lt eD
  rw [dL, dE, dD, coreFhat, ← submasksOf_sum (allowed := ALL9) (by decide) (by decide) hs _ (fun T _ ⟨i, _, hi⟩ => by
    exfalso; apply hi; fin_cases i <;> decide)]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  have hcomb : ∀ (l : List Nat) (f g h : Nat → ℝ),
      (l.map f).sum + (l.map g).sum + (l.map h).sum = (l.map fun T => f T + g T + h T).sum := by
    intro l f g h; induction l with | nil => simp | cons a tl ih => simp [List.map_cons, List.sum_cons]; linarith
  rw [div_eq_mul_inv, hcomb, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro T hT
  obtain ⟨hTlt, hTsub, _⟩ := hts_spec.2.1 T hT
  obtain ⟨vL, vE, vD, _, _⟩ := vec_LED_get hTlt
  rw [coreCond_fourier, finsetToMask_maskToFinset hTlt, ← vL, ← vE, ← vD, prod_bias3_const,
      popcnt9_eq, maskToFinset_sub hs hTlt hTsub]; ring

private lemma list_sum_map_add2 {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map f).sum + (l.map g).sum = (l.map fun T => f T + g T).sum := by
  induction l with | nil => simp | cons a tl ih => simp [List.map_cons, List.sum_cons]; linarith

lemma rowLD_sound {s : Nat} (hs : s < 512) {row : RowLD}
    (hck : checkRowLD L_VEC D_VEC s row = true) (m x : ℝ) :
    coreFhat 0 m 0 0 x x x (maskToFinset s) =
      ((row.map fun e => (e.2.1 : ℝ) * x ^ e.1).sum +
       m * (row.map fun e => (e.2.2 : ℝ) * x ^ e.1).sum) / 256 := by
  unfold checkRowLD at hck; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨hrow_lt, heq⟩ := hck
  set ts := submasksOf (freeBits ALL9 s) s
  have hts_spec := submasksOf_spec (freeBits ALL9 s) ((by decide : ALL9.Nodup).filter _) s hs
    (fun b hb => by simp only [freeBits, List.mem_filter, Bool.not_eq_true', ALL9, List.mem_cons, List.not_mem_nil, or_false] at hb; exact ⟨by omega, hb.2⟩)
  have hts_lt : ∀ T ∈ ts, popcnt9 (T - s) < 10 := fun _ _ => by
    rw [popcnt9_eq]; exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by decide))
  obtain ⟨t1, t2⟩ := foldl_pair (fun a T => addBin (popcnt9 (T - s)) (Vec.get L_VEC T) a)
    (fun a T => addBin (popcnt9 (T - s)) (Vec.get D_VEC T) a) ts (List.replicate 10 0) (List.replicate 10 0)
  obtain ⟨r1, r2⟩ := foldl_pair (fun a (e : Nat × Int × Int) => addBin e.1 e.2.1 a)
    (fun a (e : Nat × Int × Int) => addBin e.1 e.2.2 a) row (List.replicate 10 0) (List.replicate 10 0)
  have eL := congrArg Prod.fst heq; have eD := congrArg Prod.snd heq
  rw [t1, r1] at eL; rw [t2, r2] at eD
  have dL := dotList_eq_of_foldl 10 (fun d => x ^ d) _ _ _ _ _ _ hts_lt hrow_lt eL
  have dD := dotList_eq_of_foldl 10 (fun d => x ^ d) _ _ _ _ _ _ hts_lt hrow_lt eD
  rw [dL, dD, coreFhat, ← submasksOf_sum (allowed := ALL9) (by decide) (by decide) hs _ (fun _ _ ⟨i, _, hi⟩ => by
    exfalso; apply hi; fin_cases i <;> decide)]
  rw [← List.sum_map_mul_left, div_eq_mul_inv, list_sum_map_add2, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro T hT
  obtain ⟨hTlt, hTsub, _⟩ := hts_spec.2.1 T hT
  obtain ⟨vL, _, vD, _, _⟩ := vec_LED_get hTlt
  rw [coreCond_fourier, finsetToMask_maskToFinset hTlt, ← vL, ← vD, prod_bias3_const,
      popcnt9_eq, maskToFinset_sub hs hTlt hTsub]; ring

noncomputable def mon10 (x0 xU : ℝ) (d : Nat) : ℝ :=
  x0 ^ (d / 5) * xU ^ (d % 5)

lemma mon10_idx (x0 xU : ℝ) {a u : Nat} (_ha : a < 2) (hu : u < 5) :
    mon10 x0 xU (a * 5 + u) = x0 ^ a * xU ^ u := by
  unfold mon10
  rw [show (a * 5 + u) / 5 = a by omega, show (a * 5 + u) % 5 = u by omega]

lemma popcntU_le (s : Nat) : popcntU s ≤ 4 := by
  rw [popcntU_eq]
  have hsub : Finset.univ.filter (fun i : Fin 9 => i ≠ 0 ∧ isV i = false ∧ i ∈ maskToFinset s) ⊆
      ({1, 2, 3, 6} : Finset (Fin 9)) := by
    intro i hi; simp at hi; fin_cases i <;> simp [isV] at hi ⊢
  exact (Finset.card_le_card hsub).trans (by decide)

lemma popcntV_le (s : Nat) : popcntV s ≤ 4 := by
  rw [popcntV_eq]
  have hsub : Finset.univ.filter (fun i : Fin 9 => isV i = true ∧ i ∈ maskToFinset s) ⊆
      ({4, 5, 7, 8} : Finset (Fin 9)) := by
    intro i hi; simp at hi; fin_cases i <;> simp [isV] at hi ⊢
  exact (Finset.card_le_card hsub).trans (by decide)

lemma rowArm_sound {s : Nat} (hs : s < 512) {row : RowArm}
    (hck : checkRowArm L_VEC D_VEC EC_VEC DC_VEC s row = true) (m cEc cDc x0 xU : ℝ) :
    coreFhat 0 m cEc cDc x0 xU 0 (maskToFinset s) =
      ((row.map fun e => (e.2.1 : ℝ) * mon10 x0 xU e.1).sum +
       m * (row.map fun e => (e.2.2.1 : ℝ) * mon10 x0 xU e.1).sum +
       cEc * (row.map fun e => (e.2.2.2.1 : ℝ) * mon10 x0 xU e.1).sum +
       cDc * (row.map fun e => (e.2.2.2.2 : ℝ) * mon10 x0 xU e.1).sum) / 256 := by
  unfold checkRowArm at hck; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨hrow_lt, heq⟩ := hck
  set ts := submasksOf (freeBits U0BITS s) s
  have hts_spec := submasksOf_spec (freeBits U0BITS s) ((by decide : U0BITS.Nodup).filter _) s hs
    (fun b hb => by simp only [freeBits, List.mem_filter, Bool.not_eq_true', U0BITS, List.mem_cons, List.not_mem_nil, or_false] at hb; exact ⟨by omega, hb.2⟩)
  have hts_lt : ∀ T ∈ ts, (T - s) % 2 * 5 + popcntU (T - s) < 10 := fun T _ => by
    have := popcntU_le (T - s); omega
  have f4 : ∀ {α : Type} (l : List α) (i : α → Nat) (v1 v2 v3 v4 : α → Int) (a1 a2 a3 a4 : List Int),
      let r := l.foldl (fun p a => (addBin (i a) (v1 a) p.1, addBin (i a) (v2 a) p.2.1,
        addBin (i a) (v3 a) p.2.2.1, addBin (i a) (v4 a) p.2.2.2)) (a1, a2, a3, a4)
      r.1 = l.foldl (fun a x => addBin (i x) (v1 x) a) a1 ∧
      r.2.1 = l.foldl (fun a x => addBin (i x) (v2 x) a) a2 ∧
      r.2.2.1 = l.foldl (fun a x => addBin (i x) (v3 x) a) a3 ∧
      r.2.2.2 = l.foldl (fun a x => addBin (i x) (v4 x) a) a4 := by
    intro α l i v1 v2 v3 v4 a1 a2 a3 a4
    have p1 := foldl_pair (fun a x => addBin (i x) (v1 x) a)
      (fun q x => (addBin (i x) (v2 x) q.1, addBin (i x) (v3 x) q.2.1, addBin (i x) (v4 x) q.2.2)) l a1 (a2, a3, a4)
    have p2 := foldl_pair (fun a x => addBin (i x) (v2 x) a)
      (fun q x => (addBin (i x) (v3 x) q.1, addBin (i x) (v4 x) q.2)) l a2 (a3, a4)
    have p3 := foldl_pair (fun a x => addBin (i x) (v3 x) a)
      (fun a x => addBin (i x) (v4 x) a) l a3 a4
    exact ⟨p1.1, p1.2 ▸ p2.1, (p1.2 ▸ p2.2) ▸ p3.1, (p1.2 ▸ p2.2) ▸ p3.2⟩
  obtain ⟨t1, t2, t3, t4⟩ := f4 ts (fun T => (T - s) % 2 * 5 + popcntU (T - s))
    (Vec.get L_VEC) (Vec.get D_VEC) (Vec.get EC_VEC) (Vec.get DC_VEC) _ _ _ _
  obtain ⟨r1, r2, r3, r4⟩ := f4 row (fun e => e.1) (fun e => e.2.1) (fun e => e.2.2.1)
    (fun e => e.2.2.2.1) (fun e => e.2.2.2.2) _ _ _ _
  have eL := congrArg (fun p => p.1) heq; have eD := congrArg (fun p => p.2.1) heq
  have eEc := congrArg (fun p => p.2.2.1) heq; have eDc := congrArg (fun p => p.2.2.2) heq
  rw [t1, r1] at eL; rw [t2, r2] at eD; rw [t3, r3] at eEc; rw [t4, r4] at eDc
  have dL := dotList_eq_of_foldl 10 (mon10 x0 xU) _ _ _ _ _ _ hts_lt hrow_lt eL
  have dD := dotList_eq_of_foldl 10 (mon10 x0 xU) _ _ _ _ _ _ hts_lt hrow_lt eD
  have dEc := dotList_eq_of_foldl 10 (mon10 x0 xU) _ _ _ _ _ _ hts_lt hrow_lt eEc
  have dDc := dotList_eq_of_foldl 10 (mon10 x0 xU) _ _ _ _ _ _ hts_lt hrow_lt eDc
  rw [dL, dD, dEc, dDc, coreFhat, ← submasksOf_sum (allowed := U0BITS) (by decide) (by decide) hs _ (fun T _ ⟨i, hiT, hni⟩ => by
    have hV : isV i = true := by fin_cases i <;> simp [U0BITS, isV] at hni ⊢
    have hne : i ≠ 0 := by intro h; subst h; simp [isV] at hV
    rw [Finset.prod_eq_zero hiT (by simp [bias3, hne, hV]), mul_zero])]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
      div_eq_mul_inv, list_sum_map_add2, list_sum_map_add2, list_sum_map_add2, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro T hT
  obtain ⟨hTlt, hTsub, hTall⟩ := hts_spec.2.1 T hT
  obtain ⟨vL, _, vD, vEc, vDc⟩ := vec_LED_get hTlt
  have hms := maskToFinset_sub hs hTlt hTsub
  have hsub_mask : finsetToMask (maskToFinset T \ maskToFinset s) = T - s := by
    rw [← hms, finsetToMask_maskToFinset (by omega : T - s < 512)]
  have hnoV : ∀ j ∈ maskToFinset T \ maskToFinset s, isV j = false := fun j hj => by
    have hm := (List.mem_filter.mp (hTall j hj)).1
    fin_cases j <;> simp [U0BITS, isV] at hm ⊢
  rw [coreCond_fourier, finsetToMask_maskToFinset hTlt, ← vL, ← vD, ← vEc, ← vDc,
      prod_bias3_v0 x0 xU _ hnoV, mon10_idx x0 xU (by omega) (by have := popcntU_le (T - s); omega),
      popcntU_eq, hms, hsub_mask]; ring

lemma rowLDV0_sound {s : Nat} (hs : s < 512) {row : RowLD}
    (hck : checkRowLDV0 L_VEC D_VEC s row = true) (m x0 xU : ℝ) :
    coreFhat 0 m 0 0 x0 xU 0 (maskToFinset s) =
      ((row.map fun e => (e.2.1 : ℝ) * mon10 x0 xU e.1).sum +
       m * (row.map fun e => (e.2.2 : ℝ) * mon10 x0 xU e.1).sum) / 256 := by
  unfold checkRowLDV0 at hck; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  obtain ⟨hrow_lt, heq⟩ := hck
  set ts := submasksOf (freeBits U0BITS s) s
  have hts_spec := submasksOf_spec (freeBits U0BITS s) ((by decide : U0BITS.Nodup).filter _) s hs
    (fun b hb => by simp only [freeBits, List.mem_filter, Bool.not_eq_true', U0BITS, List.mem_cons, List.not_mem_nil, or_false] at hb; exact ⟨by omega, hb.2⟩)
  have hts_lt : ∀ T ∈ ts, (T - s) % 2 * 5 + popcntU (T - s) < 10 := fun T _ => by
    have := popcntU_le (T - s); omega
  obtain ⟨t1, t2⟩ := foldl_pair (fun a T => addBin ((T - s) % 2 * 5 + popcntU (T - s)) (Vec.get L_VEC T) a)
    (fun a T => addBin ((T - s) % 2 * 5 + popcntU (T - s)) (Vec.get D_VEC T) a) ts (List.replicate 10 0) (List.replicate 10 0)
  obtain ⟨r1, r2⟩ := foldl_pair (fun a (e : Nat × Int × Int) => addBin e.1 e.2.1 a)
    (fun a (e : Nat × Int × Int) => addBin e.1 e.2.2 a) row (List.replicate 10 0) (List.replicate 10 0)
  have eL := congrArg Prod.fst heq; have eD := congrArg Prod.snd heq
  rw [t1, r1] at eL; rw [t2, r2] at eD
  have dL := dotList_eq_of_foldl 10 (mon10 x0 xU) _ _ _ _ _ _ hts_lt hrow_lt eL
  have dD := dotList_eq_of_foldl 10 (mon10 x0 xU) _ _ _ _ _ _ hts_lt hrow_lt eD
  rw [dL, dD, coreFhat, ← submasksOf_sum (allowed := U0BITS) (by decide) (by decide) hs _ (fun T _ ⟨i, hiT, hni⟩ => by
    have hV : isV i = true := by fin_cases i <;> simp [U0BITS, isV] at hni ⊢
    have hne : i ≠ 0 := by intro h; subst h; simp [isV] at hV
    rw [Finset.prod_eq_zero hiT (by simp [bias3, hne, hV]), mul_zero])]
  rw [← List.sum_map_mul_left, div_eq_mul_inv, list_sum_map_add2, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro T hT
  obtain ⟨hTlt, hTsub, hTall⟩ := hts_spec.2.1 T hT
  obtain ⟨vL, _, vD, _, _⟩ := vec_LED_get hTlt
  have hms := maskToFinset_sub hs hTlt hTsub
  have hsub_mask : finsetToMask (maskToFinset T \ maskToFinset s) = T - s := by
    rw [← hms, finsetToMask_maskToFinset (by omega : T - s < 512)]
  have hnoV : ∀ j ∈ maskToFinset T \ maskToFinset s, isV j = false := fun j hj => by
    have hm := (List.mem_filter.mp (hTall j hj)).1
    fin_cases j <;> simp [U0BITS, isV] at hm ⊢
  rw [coreCond_fourier, finsetToMask_maskToFinset hTlt, ← vL, ← vD, prod_bias3_v0 x0 xU _ hnoV,
      mon10_idx x0 xU (by omega) (by have := popcntU_le (T - s); omega),
      popcntU_eq, hms, hsub_mask]; ring

lemma rowZ_sound {s : Nat} (hs : s < 512) {row : RowLD}
    (hck : checkRowZ L_VEC D_VEC s row = true) (m xb : ℝ) :
    coreFhat 0 m 0 0 0 xb (-xb) (maskToFinset s) =
      ((row.map fun e => (e.2.1 : ℝ) * xb ^ e.1).sum +
       m * (row.map fun e => (e.2.2 : ℝ) * xb ^ e.1).sum) / 256 := by
  unfold checkRowZ at hck; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hck
  have hrow_lt := hck.1
  have heq := beq_iff_eq.mp hck.2
  set ts := submasksOf (freeBits UVBITS s) s
  have hts_spec := submasksOf_spec (freeBits UVBITS s) ((by decide : UVBITS.Nodup).filter _) s hs
    (fun b hb => by simp only [freeBits, List.mem_filter, Bool.not_eq_true', UVBITS, List.mem_cons, List.not_mem_nil, or_false] at hb; exact ⟨by omega, hb.2⟩)
  have hts_lt : ∀ T ∈ ts, popcntU (T - s) + popcntV (T - s) < 9 := fun T _ => by
    have := popcntU_le (T - s); have := popcntV_le (T - s); omega
  obtain ⟨t1, t2⟩ := foldl_pair
    (fun a T => addBin (popcntU (T - s) + popcntV (T - s)) ((if popcntV (T - s) % 2 == 1 then -1 else 1) * Vec.get L_VEC T) a)
    (fun a T => addBin (popcntU (T - s) + popcntV (T - s)) ((if popcntV (T - s) % 2 == 1 then -1 else 1) * Vec.get D_VEC T) a)
    ts (List.replicate 9 0) (List.replicate 9 0)
  obtain ⟨r1, r2⟩ := foldl_pair (fun a (e : Nat × Int × Int) => addBin e.1 e.2.1 a)
    (fun a (e : Nat × Int × Int) => addBin e.1 e.2.2 a) row (List.replicate 9 0) (List.replicate 9 0)
  have eL := congrArg Prod.fst heq; have eD := congrArg Prod.snd heq
  rw [t1, r1] at eL; rw [t2, r2] at eD
  have dL := dotList_eq_of_foldl 9 (fun d => xb ^ d) _ _ _ _ _ _ hts_lt hrow_lt eL
  have dD := dotList_eq_of_foldl 9 (fun d => xb ^ d) _ _ _ _ _ _ hts_lt hrow_lt eD
  rw [dL, dD, coreFhat, ← submasksOf_sum (allowed := UVBITS) (by decide) (by decide) hs _ (fun T _ ⟨i, hiT, hni⟩ => by
    have hi0 : i = 0 := by fin_cases i <;> simp [UVBITS] at hni ⊢
    subst hi0; rw [Finset.prod_eq_zero hiT (by simp [bias3]), mul_zero])]
  rw [← List.sum_map_mul_left, div_eq_mul_inv, list_sum_map_add2, ← List.sum_map_mul_right]
  congr 1; apply List.map_congr_left; intro T hT
  obtain ⟨hTlt, hTsub, hTall⟩ := hts_spec.2.1 T hT
  obtain ⟨vL, _, vD, _, _⟩ := vec_LED_get hTlt
  have hno0 : (0 : Fin 9) ∉ maskToFinset T \ maskToFinset s := fun h0 => by
    have hm := (List.mem_filter.mp (hTall 0 h0)).1; simp [UVBITS] at hm
  have hsg : ∀ c : Bool, ((if c then (-1 : Int) else 1 : Int) : ℝ) = if c then -1 else 1 := fun c => by cases c <;> simp
  rw [coreCond_fourier, finsetToMask_maskToFinset hTlt, ← vL, ← vD, prod_bias3_z xb _ hno0,
      popcntU_eq, popcntV_eq, maskToFinset_sub hs hTlt hTsub, Int.cast_mul, Int.cast_mul, hsg]; ring

lemma coreFhat_g72_singleton (cE cD x : ℝ) (i : Fin 9) :
    coreFhat cE cD 0 0 x x x {i} = coreFhat cE cD 0 0 x x x {0} := by
  let g : Nat := (i.val / 3) * 24 + (i.val % 3) * 8
  have hg : g < 72 := by omega
  have hi : g72Fun g 0 = i := by
    simp [g, g72Fun, transFun, d4Fun, Fin.ext_iff]; omega
  rw [← hi, ← Finset.image_singleton, coreFhat_g72 hg]

lemma coreFhat_d4_U (cE cD cEc cDc x0 xU xV : ℝ) {i : Fin 9} (hi0 : i ≠ 0) (hiV : isV i = false) :
    coreFhat cE cD cEc cDc x0 xU xV {i} = coreFhat cE cD cEc cDc x0 xU xV {1} := by
  have hk : ∃ k < 8, d4Fun k 1 = i := by
    fin_cases i <;> simp [isV] at hi0 hiV ⊢
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨4, by omega, by decide⟩
    · exact ⟨6, by omega, by decide⟩
  obtain ⟨k, hkl, hke⟩ := hk
  rw [← hke, ← Finset.image_singleton, coreFhat_d4 hkl]

lemma coreFhat_d4_V (cE cD cEc cDc x0 xU xV : ℝ) {i : Fin 9} (hiV : isV i = true) :
    coreFhat cE cD cEc cDc x0 xU xV {i} = coreFhat cE cD cEc cDc x0 xU xV {4} := by
  have hk : ∃ k < 8, d4Fun k 4 = i := by
    fin_cases i <;> simp [isV] at hiV ⊢
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨3, by omega, by decide⟩
  obtain ⟨k, hkl, hke⟩ := hk
  rw [← hke, ← Finset.image_singleton, coreFhat_d4 hkl]

end C71a

module

public import C71a.TableDefs

@[expose] public section

namespace C71a

private def histV9 (rep : V9 Nat) : V9 Nat :=
  (List.range 511).foldl (fun acc s0 => v9Upd (· + 1) acc (v9Get rep (s0 + 1))) (v9Rep 0)

private lemma histV9_eq (rep : V9 Nat) (hbnd : ∀ s0 < 511, v9Get rep (s0 + 1) < 512)
    {r : Nat} (hr : r < 512) :
    v9Get (histV9 rep) r =
      (List.range 511).foldl (fun acc s0 => if v9Get rep (s0 + 1) == r then acc + 1 else acc) 0 := by
  have go : ∀ (k : Nat), k ≤ 511 → ∀ (v : V9 Nat) (c : Nat), v9Get v r = c →
      v9Get ((List.range k).foldl (fun acc s0 => v9Upd (· + 1) acc (v9Get rep (s0 + 1))) v) r =
      (List.range k).foldl (fun acc s0 => if v9Get rep (s0 + 1) == r then acc + 1 else acc) c := by
    intro k; induction k with
    | zero => intro _ v c hc; exact hc
    | succ k ih =>
      intro hk v c hc
      rw [List.range_succ, List.foldl_append, List.foldl_append,
          List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil,
          v9Get_upd _ _ (hbnd k (by omega)) hr, ih (by omega) v c hc]
      by_cases he : v9Get rep (k + 1) = r
      · simp [he]
      · simp [he, Ne.symm he]
  exact go 511 le_rfl (v9Rep 0) 0 (v9Get_rep 0 r)

private def memV9 (xs : List Nat) : V9 Bool :=
  xs.foldl (fun acc r => v9Upd (fun _ => true) acc r) (v9Rep false)

private lemma memV9_true {xs : List Nat} (hxs : ∀ r ∈ xs, r < 512) {r : Nat} (hr : r < 512)
    (hm : v9Get (memV9 xs) r = true) : xs.any (· == r) = true := by
  have go : ∀ (l : List Nat) (v : V9 Bool), (∀ x ∈ l, x < 512) →
      v9Get (l.foldl (fun acc x => v9Upd (fun _ => true) acc x) v) r = true →
      v9Get v r = true ∨ l.any (· == r) = true := by
    intro l; induction l with
    | nil => intro v _ h; exact Or.inl h
    | cons x xs ih =>
      intro v hl h; rw [List.foldl_cons] at h
      rcases ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h with h1 | h2
      · rw [v9Get_upd _ _ (hl x List.mem_cons_self) hr] at h1
        by_cases he : r = x
        · exact Or.inr (by simp [he])
        · simp only [he, ↓reduceIte] at h1; exact Or.inl h1
      · exact Or.inr (by simp [h2])
  rcases go xs (v9Rep false) hxs hm with h0 | h1
  · rw [v9Get_rep] at h0; exact Bool.noConfusion h0
  · exact h1

private def orbitsFast : Bool :=
  let r72 := v9OfList 0 REP72_LIST
  let g72 := v9OfList 0 G72_OF_LIST
  let r8 := v9OfList 0 REP8_LIST
  let g8 := v9OfList 0 G8_OF_LIST
  let in72 := memV9 (G72_ORBS.map Prod.fst)
  let in8 := memV9 (D4_ORBS.map Prod.fst)
  let h72 := histV9 r72
  let h8 := histV9 r8
  (G72_ORBS.map Prod.fst).Nodup &&
  (D4_ORBS.map Prod.fst).Nodup &&
  (G72_ORBS.all fun (r, mult, sz, _) =>
    r < 512 && 0 < r && sz == pop9 r && mult == v9Get h72 r) &&
  (D4_ORBS.all fun (r, mult, h0, nU, nV, _) =>
    r < 512 && 0 < r && h0 == (r % 2) && nU == popU r && nV == popV r && mult == v9Get h8 r) &&
  ((List.range 511).all fun s0 =>
    let s := s0 + 1; let r := v9Get r72 s; let g := v9Get g72 s
    let f := g72Fun g
    r < 512 && g < 72 &&
    perm9 (2 ^ (f 0).val) (2 ^ (f 1).val) (2 ^ (f 2).val) (2 ^ (f 3).val)
      (2 ^ (f 4).val) (2 ^ (f 5).val) (2 ^ (f 6).val) (2 ^ (f 7).val) (2 ^ (f 8).val) r == s &&
    v9Get in72 r) &&
  ((List.range 511).all fun s0 =>
    let s := s0 + 1; let r := v9Get r8 s; let k := v9Get g8 s
    let f := d4Fun k
    r < 512 && k < 8 &&
    perm9 (2 ^ (f 0).val) (2 ^ (f 1).val) (2 ^ (f 2).val) (2 ^ (f 3).val)
      (2 ^ (f 4).val) (2 ^ (f 5).val) (2 ^ (f 6).val) (2 ^ (f 7).val) (2 ^ (f 8).val) r == s &&
    v9Get in8 r)

private lemma orbitsFast_ok : orbitsFast = true := by decide +kernel

lemma orbitsCheck_ok : orbitsCheck = true := by
  have h := orbitsFast_ok; unfold orbitsFast at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hnd72, hnd8⟩, ho72⟩, ho8⟩, hs72⟩, hs8⟩ := h
  have hr72_b : ∀ s0 < 511, v9Get (v9OfList 0 REP72_LIST) (s0 + 1) < 512 := fun s0 hs0 => by
    have x := List.all_eq_true.mp hs72 s0 (List.mem_range.mpr hs0)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x; exact x.1.1.1
  have hr8_b : ∀ s0 < 511, v9Get (v9OfList 0 REP8_LIST) (s0 + 1) < 512 := fun s0 hs0 => by
    have x := List.all_eq_true.mp hs8 s0 (List.mem_range.mpr hs0)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x; exact x.1.1.1
  have hlo72 : ∀ r ∈ G72_ORBS.map Prod.fst, r < 512 := by
    intro r hr; obtain ⟨⟨r', m, sz, ki⟩, hm, rfl⟩ := List.mem_map.mp hr
    have x := List.all_eq_true.mp ho72 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x; exact x.1.1.1
  have hlo8 : ∀ r ∈ D4_ORBS.map Prod.fst, r < 512 := by
    intro r hr; obtain ⟨⟨r', m, h0, nU, nV, ki⟩, hm, rfl⟩ := List.mem_map.mp hr
    have x := List.all_eq_true.mp ho8 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x; exact x.1.1.1.1.1
  have hfold_eq : ∀ (xs : List Nat) (r : Nat),
      (List.range 511).foldl (fun acc s0 => if Vec.get (Vec.ofList 0 9 xs) (s0 + 1) == r then acc + 1 else acc) 0 =
      (List.range 511).foldl (fun acc s0 => if v9Get (v9OfList 0 xs) (s0 + 1) == r then acc + 1 else acc) 0 := by
    intro xs r
    have go : ∀ (l : List Nat), (∀ u ∈ l, u < 511) → ∀ a,
        l.foldl (fun acc s0 => if Vec.get (Vec.ofList 0 9 xs) (s0 + 1) == r then acc + 1 else acc) a =
        l.foldl (fun acc s0 => if v9Get (v9OfList 0 xs) (s0 + 1) == r then acc + 1 else acc) a := by
      intro l; induction l with
      | nil => intro _ _; rfl
      | cons u us ih =>
        intro hl a; simp only [List.foldl_cons]
        rw [v9Get_ofList 0 xs (by have := hl u List.mem_cons_self; omega)]
        exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _
    exact go _ (fun u hu => List.mem_range.mp hu) 0
  unfold orbitsCheck; dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hnd72, hnd8⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true]; intro s0 hs0
    have hs1 : s0 + 1 < 512 := by have := List.mem_range.mp hs0; omega
    have x := List.all_eq_true.mp hs72 s0 hs0
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at x ⊢
    rw [← v9Get_ofList 0 REP72_LIST hs1, ← v9Get_ofList 0 G72_OF_LIST hs1, permMask_eq_perm9]
    refine ⟨⟨x.1.1.2, x.1.2⟩, ?_⟩
    have hm := memV9_true hlo72 x.1.1.1 x.2
    rw [List.any_eq_true] at hm ⊢; obtain ⟨_, hy, he⟩ := hm
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy; exact ⟨o, ho, by simpa using he⟩
  · rw [List.all_eq_true]; rintro ⟨r, mult, sz, ki⟩ hm
    have x := List.all_eq_true.mp ho72 _ hm
    dsimp only at x ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at x
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [pop9_eq x.1.1.1, hfold_eq, ← histV9_eq _ hr72_b x.1.1.1]
    exact ⟨⟨⟨x.1.1.1, x.1.1.2⟩, beq_iff_eq.mpr x.1.2⟩, beq_iff_eq.mpr x.2⟩
  · rw [List.all_eq_true]; intro s0 hs0
    have hs1 : s0 + 1 < 512 := by have := List.mem_range.mp hs0; omega
    have x := List.all_eq_true.mp hs8 s0 hs0
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at x ⊢
    rw [← v9Get_ofList 0 REP8_LIST hs1, ← v9Get_ofList 0 G8_OF_LIST hs1, permMask_eq_perm9]
    refine ⟨⟨x.1.1.2, x.1.2⟩, ?_⟩
    have hm := memV9_true hlo8 x.1.1.1 x.2
    rw [List.any_eq_true] at hm ⊢; obtain ⟨_, hy, he⟩ := hm
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy; exact ⟨o, ho, by simpa using he⟩
  · rw [List.all_eq_true]; rintro ⟨r, mult, h0, nU, nV, ki⟩ hm
    have x := List.all_eq_true.mp ho8 _ hm
    dsimp only at x ⊢; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at x
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [popU_eq x.1.1.1.1.1, popV_eq x.1.1.1.1.1, hfold_eq, ← histV9_eq _ hr8_b x.1.1.1.1.1]
    exact ⟨⟨⟨⟨⟨x.1.1.1.1.1, x.1.1.1.1.2⟩, beq_iff_eq.mpr x.1.1.1.2⟩, beq_iff_eq.mpr x.1.1.2⟩, beq_iff_eq.mpr x.1.2⟩, beq_iff_eq.mpr x.2⟩

end C71a

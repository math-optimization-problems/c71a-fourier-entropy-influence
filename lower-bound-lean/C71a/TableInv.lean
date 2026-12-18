module

public import C71a.TableDefs

@[expose] public section

namespace C71a

private def checkEDV9 (lo : Nat) : Bool :=
  let ev := E_V9; let dv := D_V9; let ecv := EC_V9; let dcv := DC_V9
  (List.range 64).all fun j =>
    let s := lo + j
    eInt s == v9Get ev s && dInt s == v9Get dv s &&
    ecInt s == v9Get ecv s && dcInt s == v9Get dcv s

private lemma edV9_0 : checkEDV9 0 = true := by decide +kernel
private lemma edV9_1 : checkEDV9 64 = true := by decide +kernel
private lemma edV9_2 : checkEDV9 128 = true := by decide +kernel
private lemma edV9_3 : checkEDV9 192 = true := by decide +kernel
private lemma edV9_4 : checkEDV9 256 = true := by decide +kernel
private lemma edV9_5 : checkEDV9 320 = true := by decide +kernel
private lemma edV9_6 : checkEDV9 384 = true := by decide +kernel
private lemma edV9_7 : checkEDV9 448 = true := by decide +kernel

lemma edVec_ok {s : Nat} (hs : s < 512) :
    Vec.get E_VEC s = eInt s ∧ Vec.get D_VEC s = dInt s ∧
    Vec.get EC_VEC s = ecInt s ∧ Vec.get DC_VEC s = dcInt s := by
  have go : ∀ lo : Nat, checkEDV9 lo = true → lo ≤ s → s < lo + 64 →
      Vec.get E_VEC s = eInt s ∧ Vec.get D_VEC s = dInt s ∧
      Vec.get EC_VEC s = ecInt s ∧ Vec.get DC_VEC s = dcInt s := fun lo hc h1 h2 => by
    have h := List.all_eq_true.mp hc (s - lo) (List.mem_range.mpr (by omega))
    simp only [show lo + (s - lo) = s by omega, Bool.and_eq_true, beq_iff_eq] at h
    unfold E_VEC D_VEC EC_VEC DC_VEC
    rw [← v9Get_ofList 0 E_LIST hs, ← v9Get_ofList 0 D_LIST hs,
        ← v9Get_ofList 0 EC_LIST hs, ← v9Get_ofList 0 DC_LIST hs]
    exact ⟨h.1.1.1.symm, h.1.1.2.symm, h.1.2.symm, h.2.symm⟩
  by_cases h1 : s < 64; · exact go 0 edV9_0 (by omega) h1
  by_cases h2 : s < 128; · exact go 64 edV9_1 (by omega) h2
  by_cases h3 : s < 192; · exact go 128 edV9_2 (by omega) h3
  by_cases h4 : s < 256; · exact go 192 edV9_3 (by omega) h4
  by_cases h5 : s < 320; · exact go 256 edV9_4 (by omega) h5
  by_cases h6 : s < 384; · exact go 320 edV9_5 (by omega) h6
  by_cases h7 : s < 448; · exact go 384 edV9_6 (by omega) h7
  exact go 448 edV9_7 (by omega) (by omega)

private def pFlip (s : Nat) : Nat := (s % 8) + ((s / 8) % 8) * 64 + (s / 64) * 8
private def pTrans (s : Nat) : Nat := perm9 1 8 64 2 16 128 4 32 256 s
private def pShR (s : Nat) : Nat := (s % 8) * 8 + ((s / 8) % 8) * 64 + (s / 64)
private def pShC (s : Nat) : Nat := perm9 2 4 1 16 32 8 128 256 64 s

private lemma gens_inv_ok :
    (let lv := L_V9; let ev := E_V9; let dv := D_V9; let ecv := EC_V9; let dcv := DC_V9
     (List.range 512).all fun s =>
       let a := pFlip s; let b := pTrans s; let c := pShR s; let d := pShC s
       let vl := v9Get lv s; let ve := v9Get ev s; let vd := v9Get dv s
       let vec := v9Get ecv s; let vdc := v9Get dcv s
       a < 512 && b < 512 && c < 512 && d < 512 &&
       v9Get lv a == vl && v9Get ev a == ve && v9Get dv a == vd && v9Get ecv a == vec && v9Get dcv a == vdc &&
       v9Get lv b == vl && v9Get ev b == ve && v9Get dv b == vd && v9Get ecv b == vec && v9Get dcv b == vdc &&
       v9Get lv c == vl && v9Get ev c == ve && v9Get dv c == vd &&
       v9Get lv d == vl && v9Get ev d == ve && v9Get dv d == vd) = true := by
  decide +kernel

private lemma gens_match_ok :
    (List.range 512).all (fun s =>
      perm9 (2 ^ (d4Fun 1 0).val) (2 ^ (d4Fun 1 1).val) (2 ^ (d4Fun 1 2).val) (2 ^ (d4Fun 1 3).val)
        (2 ^ (d4Fun 1 4).val) (2 ^ (d4Fun 1 5).val) (2 ^ (d4Fun 1 6).val) (2 ^ (d4Fun 1 7).val) (2 ^ (d4Fun 1 8).val) s == pFlip s &&
      perm9 (2 ^ (d4Fun 4 0).val) (2 ^ (d4Fun 4 1).val) (2 ^ (d4Fun 4 2).val) (2 ^ (d4Fun 4 3).val)
        (2 ^ (d4Fun 4 4).val) (2 ^ (d4Fun 4 5).val) (2 ^ (d4Fun 4 6).val) (2 ^ (d4Fun 4 7).val) (2 ^ (d4Fun 4 8).val) s == pTrans s &&
      perm9 (2 ^ (transFun 1 0 0).val) (2 ^ (transFun 1 0 1).val) (2 ^ (transFun 1 0 2).val) (2 ^ (transFun 1 0 3).val)
        (2 ^ (transFun 1 0 4).val) (2 ^ (transFun 1 0 5).val) (2 ^ (transFun 1 0 6).val) (2 ^ (transFun 1 0 7).val) (2 ^ (transFun 1 0 8).val) s == pShR s &&
      perm9 (2 ^ (transFun 0 1 0).val) (2 ^ (transFun 0 1 1).val) (2 ^ (transFun 0 1 2).val) (2 ^ (transFun 0 1 3).val)
        (2 ^ (transFun 0 1 4).val) (2 ^ (transFun 0 1 5).val) (2 ^ (transFun 0 1 6).val) (2 ^ (transFun 0 1 7).val) (2 ^ (transFun 0 1 8).val) s == pShC s) = true := by
  decide +kernel

private lemma permMask_comp {f g : Fin 9 → Fin 9} (hgi : Function.Injective g) (s : Nat) :
    permMask (fun i => f (g i)) s = permMask f (permMask g s) := by
  have hbit : ∀ j : Fin 9, hasBit (permMask g s) (g j).val = hasBit s j.val := fun j => by
    have haux : ∀ (l : List (Fin 9)) (a : Nat), l.Nodup → (∀ x ∈ l, !hasBit a (g x).val) →
        hasBit (l.foldl (fun acc x => if hasBit s x.val then acc + 2 ^ (g x).val else acc) a) (g j).val =
        if j ∈ l then hasBit s j.val else hasBit a (g j).val := by
      intro l; induction l with
      | nil => intro a _ _; simp
      | cons x xs ih =>
        intro a hnd hnb; obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd; rw [List.foldl_cons]
        cases hux : hasBit s x.val
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih a hnd' (fun y hy => hnb y (List.mem_cons_of_mem _ hy))]
          by_cases hjx : j = x
          · subst hjx; simp only [hxn, ↓reduceIte, List.mem_cons_self, hux]
            have := hnb j List.mem_cons_self; simp at this; exact this
          · simp [hjx]
        · simp only [↓reduceIte]
          have hx0 : (a / 2 ^ (g x).val) % 2 = 0 := by
            have := hnb x List.mem_cons_self; unfold hasBit at this
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this; omega
          rw [ih _ hnd' (fun y hy => by
            have hne : (g y).val ≠ (g x).val := fun he => hxn (hgi (Fin.ext he) ▸ hy)
            unfold hasBit; rw [add_pow2_bit a (g x).val (g y).val hx0]; simp only [hne, ↓reduceIte]
            exact hnb y (List.mem_cons_of_mem _ hy))]
          by_cases hjx : j = x
          · subst hjx; simp only [hxn, ↓reduceIte, List.mem_cons_self, hasBit,
              add_pow2_bit a (g j).val (g j).val hx0]; exact hux.symm
          · simp only [List.mem_cons, hjx, false_or]
            by_cases hjxs : j ∈ xs
            · simp [hjxs]
            · have hne : (g j).val ≠ (g x).val := fun he => hjx (hgi (Fin.ext he))
              simp only [hjxs, ↓reduceIte, hasBit, add_pow2_bit a (g x).val (g j).val hx0, hne]
    simpa [permMask] using haux (List.finRange 9) 0 (List.nodup_finRange 9) (fun _ _ => by simp [hasBit])
  have hfold : ∀ (l : List (Fin 9)) (a : Nat),
      (l.map g).foldl (fun acc y => acc + if hasBit (permMask g s) y.val then 2 ^ (f y).val else 0) a =
      l.foldl (fun acc x => acc + if hasBit s x.val then 2 ^ (f (g x)).val else 0) a := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons, hbit x, ih]
  have hperm : List.Perm ((List.finRange 9).map g) (List.finRange 9) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange 9).map hgi) (List.nodup_finRange 9)).mpr fun y => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact (Finite.injective_iff_surjective.mp hgi) y
  have hcomm : ∀ (l1 l2 : List (Fin 9)), List.Perm l1 l2 → ∀ (F : Fin 9 → Nat) (a : Nat),
      l1.foldl (fun acc y => acc + F y) a = l2.foldl (fun acc y => acc + F y) a := by
    intro l1 l2 hp F; induction hp with
    | nil => intro _; rfl
    | cons _ _ ih => intro a; exact ih _
    | swap _ _ _ => intro a; simp only [List.foldl_cons]; congr 1; omega
    | trans _ _ ih1 ih2 => intro a; exact (ih1 a).trans (ih2 a)
  have hrew : ∀ (h : Fin 9 → Fin 9) (u : Nat),
      permMask h u = (List.finRange 9).foldl (fun acc y => acc + if hasBit u y.val then 2 ^ (h y).val else 0) 0 := by
    intro h u; unfold permMask
    congr 1; funext acc y; cases hasBit u y.val <;> simp
  rw [hrew, hrew, ← hfold (List.finRange 9) 0]
  exact hcomm _ _ hperm (fun y => if hasBit (permMask g s) y.val then 2 ^ (f y).val else 0) 0

private abbrev D4Inv (f : Fin 9 → Fin 9) : Prop :=
  ∀ s < 512, let ns := permMask f s
    ns < 512 ∧ v9Get L_V9 ns = v9Get L_V9 s ∧ v9Get E_V9 ns = v9Get E_V9 s ∧
    v9Get D_V9 ns = v9Get D_V9 s ∧ v9Get EC_V9 ns = v9Get EC_V9 s ∧ v9Get DC_V9 ns = v9Get DC_V9 s

private abbrev TrInv (f : Fin 9 → Fin 9) : Prop :=
  ∀ s < 512, let ns := permMask f s
    ns < 512 ∧ v9Get L_V9 ns = v9Get L_V9 s ∧ v9Get E_V9 ns = v9Get E_V9 s ∧ v9Get D_V9 ns = v9Get D_V9 s

private lemma d4_step {f g : Fin 9 → Fin 9} (hf : D4Inv f) (hgi : Function.Injective g) (hg : D4Inv g) :
    D4Inv (fun i => f (g i)) := fun s hs => by
  obtain ⟨h1, l1, e1, d1, ec1, dc1⟩ := hg s hs
  obtain ⟨h2, l2, e2, d2, ec2, dc2⟩ := hf (permMask g s) h1
  dsimp only; rw [permMask_comp hgi s]
  exact ⟨h2, l2.trans l1, e2.trans e1, d2.trans d1, ec2.trans ec1, dc2.trans dc1⟩

private lemma tr_step {f g : Fin 9 → Fin 9} (hf : TrInv f) (hgi : Function.Injective g) (hg : TrInv g) :
    TrInv (fun i => f (g i)) := fun s hs => by
  obtain ⟨h1, l1, e1, d1⟩ := hg s hs
  obtain ⟨h2, l2, e2, d2⟩ := hf (permMask g s) h1
  dsimp only; rw [permMask_comp hgi s]
  exact ⟨h2, l2.trans l1, e2.trans e1, d2.trans d1⟩

private lemma permMask_id {s : Nat} (hs : s < 512) : permMask id s = s := by
  have hck : (List.range 512).all (fun u => perm9 1 2 4 8 16 32 64 128 256 u == u) = true := by decide +kernel
  rw [permMask_eq_perm9 id s]
  exact beq_iff_eq.mp (List.all_eq_true.mp hck s (List.mem_range.mpr hs))

private lemma d4_inj {k : Nat} (hk : k < 8) : Function.Injective (d4Fun k) := by
  have h := List.all_eq_true.mp d4_bij_check k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro a b hab
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 9)).mp h.1.1 a (List.mem_finRange a) b (List.mem_finRange b) hab

private lemma tr_inj {dr dc : Nat} (h1 : dr < 3) (h2 : dc < 3) : Function.Injective (transFun dr dc) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp trans_bij_check dr (List.mem_range.mpr h1)) dc (List.mem_range.mpr h2)
  simp only [decide_eq_true_eq] at h
  intro a b hab
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 9)).mp h a (List.mem_finRange a) b (List.mem_finRange b) hab

lemma invCheck_ok : invCheck = true := by
  have hpm : ∀ s < 512,
      permMask (d4Fun 1) s = pFlip s ∧ permMask (d4Fun 4) s = pTrans s ∧
      permMask (transFun 1 0) s = pShR s ∧ permMask (transFun 0 1) s = pShC s := fun s hs => by
    have h := List.all_eq_true.mp gens_match_ok s (List.mem_range.mpr hs)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [permMask_eq_perm9, permMask_eq_perm9, permMask_eq_perm9, permMask_eq_perm9]
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have g1 : D4Inv (d4Fun 1) := fun s hs => by
    have h := List.all_eq_true.mp gens_inv_ok s (List.mem_range.mpr hs)
    dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    dsimp only; rw [(hpm s hs).1]
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have g4 : D4Inv (d4Fun 4) := fun s hs => by
    have h := List.all_eq_true.mp gens_inv_ok s (List.mem_range.mpr hs)
    dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    dsimp only; rw [(hpm s hs).2.1]
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩
  have gr1 : TrInv (transFun 1 0) := fun s hs => by
    have h := List.all_eq_true.mp gens_inv_ok s (List.mem_range.mpr hs)
    dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    dsimp only; rw [(hpm s hs).2.2.1]
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩
  have gc1 : TrInv (transFun 0 1) := fun s hs => by
    have h := List.all_eq_true.mp gens_inv_ok s (List.mem_range.mpr hs)
    dsimp only at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    dsimp only; rw [(hpm s hs).2.2.2]
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have e0 : d4Fun 0 = id := by funext i; fin_cases i <;> decide
  have e5 : (fun i => d4Fun 4 (d4Fun 1 i)) = d4Fun 5 := by funext i; fin_cases i <;> decide
  have e6 : (fun i => d4Fun 1 (d4Fun 4 i)) = d4Fun 6 := by funext i; fin_cases i <;> decide
  have e2 : (fun i => d4Fun 4 (d4Fun 6 i)) = d4Fun 2 := by funext i; fin_cases i <;> decide
  have e3 : (fun i => d4Fun 1 (d4Fun 2 i)) = d4Fun 3 := by funext i; fin_cases i <;> decide
  have e7 : (fun i => d4Fun 4 (d4Fun 3 i)) = d4Fun 7 := by funext i; fin_cases i <;> decide
  have g0 : D4Inv (d4Fun 0) := fun s hs => by dsimp only; rw [e0, permMask_id hs]; exact ⟨hs, rfl, rfl, rfl, rfl, rfl⟩
  have g5 : D4Inv (d4Fun 5) := e5 ▸ d4_step g4 (d4_inj (by omega)) g1
  have g6 : D4Inv (d4Fun 6) := e6 ▸ d4_step g1 (d4_inj (by omega)) g4
  have g2 : D4Inv (d4Fun 2) := e2 ▸ d4_step g4 (d4_inj (by omega)) g6
  have g3 : D4Inv (d4Fun 3) := e3 ▸ d4_step g1 (d4_inj (by omega)) g2
  have g7 : D4Inv (d4Fun 7) := e7 ▸ d4_step g4 (d4_inj (by omega)) g3
  have tr_id : transFun 0 0 = id := by funext i; fin_cases i <;> decide
  have tr_r2 : (fun i => transFun 1 0 (transFun 1 0 i)) = transFun 2 0 := by funext i; fin_cases i <;> decide
  have tr_c2 : (fun i => transFun 0 1 (transFun 0 1 i)) = transFun 0 2 := by funext i; fin_cases i <;> decide
  have tr_comp : ∀ dr dc, dr < 3 → dc < 3 → (fun i => transFun dr 0 (transFun 0 dc i)) = transFun dr dc := by
    intro dr dc hdr hdc; funext i
    match dr, dc with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => fin_cases i <;> decide
    | _ + 3, _ | _, _ + 3 => omega
  have g00 : TrInv (transFun 0 0) := fun s hs => by dsimp only; rw [tr_id, permMask_id hs]; exact ⟨hs, rfl, rfl, rfl⟩
  have gr2 : TrInv (transFun 2 0) := tr_r2 ▸ tr_step gr1 (tr_inj (by omega) (by omega)) gr1
  have gc2 : TrInv (transFun 0 2) := tr_c2 ▸ tr_step gc1 (tr_inj (by omega) (by omega)) gc1
  unfold invCheck L_VEC E_VEC D_VEC EC_VEC DC_VEC; dsimp only
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro k hk s hs
    have hfin : let ns := permMask (d4Fun k) s; ns < 512 ∧ v9Get L_V9 ns = v9Get L_V9 s ∧ v9Get E_V9 ns = v9Get E_V9 s ∧ v9Get D_V9 ns = v9Get D_V9 s ∧ v9Get EC_V9 ns = v9Get EC_V9 s ∧ v9Get DC_V9 ns = v9Get DC_V9 s := by
      match k with
      | 0 => exact g0 s hs | 1 => exact g1 s hs | 2 => exact g2 s hs | 3 => exact g3 s hs
      | 4 => exact g4 s hs | 5 => exact g5 s hs | 6 => exact g6 s hs | 7 => exact g7 s hs
      | _ + 8 => omega
    obtain ⟨hn, h1, h2, h3, h4, h5⟩ := hfin
    rw [← v9Get_ofList 0 L_LIST hn, ← v9Get_ofList 0 L_LIST hs,
        ← v9Get_ofList 0 E_LIST hn, ← v9Get_ofList 0 E_LIST hs,
        ← v9Get_ofList 0 D_LIST hn, ← v9Get_ofList 0 D_LIST hs,
        ← v9Get_ofList 0 EC_LIST hn, ← v9Get_ofList 0 EC_LIST hs,
        ← v9Get_ofList 0 DC_LIST hn, ← v9Get_ofList 0 DC_LIST hs]
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · intro dr hdr dc hdc s hs
    have gr : TrInv (transFun dr 0) := by match dr with | 0 => exact g00 | 1 => exact gr1 | 2 => exact gr2 | _ + 3 => omega
    have gc : TrInv (transFun 0 dc) := by match dc with | 0 => exact g00 | 1 => exact gc1 | 2 => exact gc2 | _ + 3 => omega
    have hfin := (tr_comp dr dc hdr hdc ▸ tr_step gr (tr_inj (by omega) hdc) gc : TrInv (transFun dr dc)) s hs
    obtain ⟨hn, h1, h2, h3⟩ := hfin
    rw [← v9Get_ofList 0 L_LIST hn, ← v9Get_ofList 0 L_LIST hs,
        ← v9Get_ofList 0 E_LIST hn, ← v9Get_ofList 0 E_LIST hs,
        ← v9Get_ofList 0 D_LIST hn, ← v9Get_ofList 0 D_LIST hs]
    exact ⟨⟨h1, h2⟩, h3⟩

end C71a

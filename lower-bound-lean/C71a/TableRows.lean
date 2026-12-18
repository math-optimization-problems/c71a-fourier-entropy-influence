module

public import C71a.TableDefs

@[expose] public section

namespace C71a

private lemma submasksOf_all_lt :
    ∀ (bits : List Nat) (cur : Nat), (∀ b ∈ bits, b < 9 ∧ !hasBit cur b) → bits.Nodup → cur < 512 →
      ∀ T ∈ submasksOf bits cur, cur ≤ T ∧ T < 512 := by
  intro bits; induction bits with
  | nil => intro cur _ _ hc T hT; simp only [submasksOf, List.mem_singleton] at hT; subst hT; exact ⟨le_rfl, hc⟩
  | cons b bs ih =>
    intro cur hb hnd hc T hT
    obtain ⟨hbn, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [submasksOf, List.mem_append] at hT
    rcases hT with h1 | h2
    · exact ih cur (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hnd' hc T h1
    · obtain ⟨hb9, hbnb⟩ := hb b List.mem_cons_self
      have hb0 : (cur / 2 ^ b) % 2 = 0 := by
        unfold hasBit at hbnb; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hbnb; omega
      have hlt' := add_pow2_lt512 hb9 hc hb0
      have hb' : ∀ x ∈ bs, x < 9 ∧ !hasBit (cur + 2 ^ b) x := fun x hx => by
        obtain ⟨hx9, hxnb⟩ := hb x (List.mem_cons_of_mem _ hx)
        have hne : x ≠ b := fun he => hbn (he ▸ hx)
        refine ⟨hx9, ?_⟩; unfold hasBit at hxnb ⊢
        rw [add_pow2_bit cur b x hb0]; simp only [hne, ↓reduceIte]; exact hxnb
      obtain ⟨hl, hr⟩ := ih (cur + 2 ^ b) hb' hnd' hlt' T h2
      exact ⟨Nat.le_trans (Nat.le_add_right cur (2 ^ b)) hl, hr⟩

private lemma foldl_congr {α β : Type} (l : List α) (f g : β → α → β)
    (h : ∀ a, ∀ x ∈ l, f a x = g a x) (init : β) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h init x List.mem_cons_self]
    exact ih (fun a y hy => h a y (List.mem_cons_of_mem _ hy)) _

private def checkRowLEDF (lv ev dv : V9 Int) (s : Nat) (row : RowLED) : Bool :=
  let ts := submasksOf (freeBits ALL9 s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aE, aD) T =>
    let d := pop9 (T - s)
    (addBin d (v9Get lv T) aL, addBin d (v9Get ev T) aE, addBin d (v9Get dv T) aD)) (z10, z10, z10)
  let got := row.foldl (fun (aL, aE, aD) (d, l, e, dd) =>
    (addBin d l aL, addBin d e aE, addBin d dd aD)) (z10, z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

private def checkRowLDF (lv dv : V9 Int) (s : Nat) (row : RowLD) : Bool :=
  let ts := submasksOf (freeBits ALL9 s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aD) T =>
    let d := pop9 (T - s)
    (addBin d (v9Get lv T) aL, addBin d (v9Get dv T) aD)) (z10, z10)
  let got := row.foldl (fun (aL, aD) (d, l, dd) => (addBin d l aL, addBin d dd aD)) (z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

private def checkRowArmF (lv dv ecv dcv : V9 Int) (s : Nat) (row : RowArm) : Bool :=
  let ts := submasksOf (freeBits U0BITS s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aD, aEc, aDc) T =>
    let diff := T - s; let d := (diff % 2) * 5 + popU diff
    (addBin d (v9Get lv T) aL, addBin d (v9Get dv T) aD,
     addBin d (v9Get ecv T) aEc, addBin d (v9Get dcv T) aDc)) (z10, z10, z10, z10)
  let got := row.foldl (fun (aL, aD, aEc, aDc) (d, l, dd, ec, dc) =>
    (addBin d l aL, addBin d dd aD, addBin d ec aEc, addBin d dc aDc)) (z10, z10, z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

private def checkRowLDV0F (lv dv : V9 Int) (s : Nat) (row : RowLD) : Bool :=
  let ts := submasksOf (freeBits U0BITS s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aD) T =>
    let diff := T - s; let d := (diff % 2) * 5 + popU diff
    (addBin d (v9Get lv T) aL, addBin d (v9Get dv T) aD)) (z10, z10)
  let got := row.foldl (fun (aL, aD) (d, l, dd) => (addBin d l aL, addBin d dd aD)) (z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

private def checkRowZF (lv dv : V9 Int) (s : Nat) (row : RowLD) : Bool :=
  let ts := submasksOf (freeBits UVBITS s) s
  let z9 : List Int := List.replicate 9 0
  let exp := ts.foldl (fun (aL, aD) T =>
    let diff := T - s; let u := popU diff; let v := popV diff
    let sgn : Int := if v % 2 == 1 then -1 else 1
    (addBin (u + v) (sgn * v9Get lv T) aL, addBin (u + v) (sgn * v9Get dv T) aD)) (z9, z9)
  let got := row.foldl (fun (aL, aD) (d, l, dd) => (addBin d l aL, addBin d dd aD)) (z9, z9)
  row.all (fun e => e.1 < 9) && exp == got

private lemma free_ok (allowed : List Nat) (h1 : ∀ b ∈ allowed, b < 9) (h2 : allowed.Nodup) (s : Nat) (hs : s < 512) :
    ∀ T ∈ submasksOf (freeBits allowed s) s, s ≤ T ∧ T < 512 :=
  submasksOf_all_lt _ s (fun b hb => let ⟨ha, hf⟩ := List.mem_filter.mp hb; ⟨h1 b ha, hf⟩) (h2.filter _) hs

private def zipF {α β : Type} (f : Nat → β → Bool) (xs : List (Nat × α)) (ys : List β) : Bool :=
  (List.zipWith (fun o r => decide (o.1 < 512) && f o.1 r) xs ys).all id

private lemma rows_g72_led :
    let lv := L_V9; let ev := E_V9; let dv := D_V9
    (checkRowLEDF lv ev dv 0 G72_U_LED && checkRowLEDF lv ev dv 1 G72_P_LED &&
    G72_ROWS_LED.length == G72_ORBS.length &&
    zipF (checkRowLEDF lv ev dv) G72_ORBS G72_ROWS_LED) = true := by
  decide +kernel

private lemma rows_g72_ld :
    let lv := L_V9; let dv := D_V9
    (checkRowLDF lv dv 0 G72_U_LD && checkRowLDF lv dv 1 G72_P_LD &&
    G72_ROWS_LD.length == G72_ORBS.length &&
    zipF (checkRowLDF lv dv) G72_ORBS G72_ROWS_LD) = true := by
  decide +kernel

private lemma rows_d4_arm :
    let lv := L_V9; let dv := D_V9; let ecv := EC_V9; let dcv := DC_V9
    (checkRowArmF lv dv ecv dcv 0 D4_U_ARM && checkRowArmF lv dv ecv dcv 1 D4_P0_ARM &&
    checkRowArmF lv dv ecv dcv 2 D4_P1_ARM && checkRowArmF lv dv ecv dcv 16 D4_P4_ARM &&
    D4_ROWS_ARM.length == D4_ORBS.length &&
    zipF (checkRowArmF lv dv ecv dcv) D4_ORBS D4_ROWS_ARM) = true := by
  decide +kernel

private lemma rows_d4_ld :
    let lv := L_V9; let dv := D_V9
    (checkRowLDV0F lv dv 0 D4_U_LD && checkRowLDV0F lv dv 1 D4_P0_LD &&
    checkRowLDV0F lv dv 2 D4_P1_LD && checkRowLDV0F lv dv 16 D4_P4_LD &&
    D4_ROWS_LD.length == D4_ORBS.length &&
    zipF (checkRowLDV0F lv dv) D4_ORBS D4_ROWS_LD) = true := by
  decide +kernel

private lemma rows_z :
    let lv := L_V9; let dv := D_V9
    (checkRowZF lv dv 0 Z_U_ROW && checkRowZF lv dv 1 Z_P0_ROW &&
    checkRowZF lv dv 2 Z_P1_ROW && checkRowZF lv dv 16 Z_P4_ROW &&
    Z_ROWS.length == D4_ORBS.length &&
    zipF (checkRowZF lv dv) D4_ORBS Z_ROWS) = true := by
  decide +kernel

private lemma zip_all_imp {α β : Type} {f g : α → β → Bool} {xs : List α} {ys : List β}
    (h : (List.zipWith f xs ys).all id = true) (himp : ∀ a b, f a b = true → g a b = true) :
    (List.zipWith g xs ys).all id = true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at h ⊢
      exact ⟨himp x y h.1, ih h.2⟩

private lemma zip_sub {α β : Type} (f g : Nat → β → Bool) (xs : List (Nat × α)) (ys : List β)
    (h : zipF f xs ys = true)
    (he : ∀ s < 512, ∀ r, g s r = f s r) :
    (List.zipWith (fun o r => g o.1 r) xs ys).all id = true :=
  zip_all_imp h fun o r hr => by simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; rw [he _ hr.1]; exact hr.2

lemma allRowsCheck_ok : allRowsCheck = true := by
  have hALL : (∀ b ∈ ALL9, b < 9) ∧ ALL9.Nodup := by decide
  have hU0 : (∀ b ∈ U0BITS, b < 9) ∧ U0BITS.Nodup := by decide
  have hUV : (∀ b ∈ UVBITS, b < 9) ∧ UVBITS.Nodup := by decide
  have eLED : ∀ s < 512, ∀ r, checkRowLED L_VEC E_VEC D_VEC s r = checkRowLEDF L_V9 E_V9 D_V9 s r := fun s hs r => by
    unfold checkRowLED checkRowLEDF; dsimp only; refine congrArg (fun x => r.all (fun e => e.1 < 10) && x == _) ?_
    refine foldl_congr _ _ _ (fun ⟨aL, aE, aD⟩ T hT => ?_) _
    have ⟨_, ht⟩ := free_ok ALL9 hALL.1 hALL.2 s hs T hT
    dsimp only; unfold L_VEC E_VEC D_VEC L_V9 E_V9 D_V9
    rw [pop9_eq (by omega), v9Get_ofList 0 L_LIST ht, v9Get_ofList 0 E_LIST ht, v9Get_ofList 0 D_LIST ht]
  have eLD : ∀ s < 512, ∀ r, checkRowLD L_VEC D_VEC s r = checkRowLDF L_V9 D_V9 s r := fun s hs r => by
    unfold checkRowLD checkRowLDF; dsimp only; refine congrArg (fun x => r.all (fun e => e.1 < 10) && x == _) ?_
    refine foldl_congr _ _ _ (fun ⟨aL, aD⟩ T hT => ?_) _
    have ⟨_, ht⟩ := free_ok ALL9 hALL.1 hALL.2 s hs T hT
    dsimp only; unfold L_VEC D_VEC L_V9 D_V9
    rw [pop9_eq (by omega), v9Get_ofList 0 L_LIST ht, v9Get_ofList 0 D_LIST ht]
  have eArm : ∀ s < 512, ∀ r, checkRowArm L_VEC D_VEC EC_VEC DC_VEC s r = checkRowArmF L_V9 D_V9 EC_V9 DC_V9 s r := fun s hs r => by
    unfold checkRowArm checkRowArmF; dsimp only; refine congrArg (fun x => r.all (fun e => e.1 < 10) && x == _) ?_
    refine foldl_congr _ _ _ (fun ⟨aL, aD, aEc, aDc⟩ T hT => ?_) _
    have ⟨_, ht⟩ := free_ok U0BITS hU0.1 hU0.2 s hs T hT
    dsimp only; unfold L_VEC D_VEC EC_VEC DC_VEC L_V9 D_V9 EC_V9 DC_V9
    rw [popU_eq (by omega), v9Get_ofList 0 L_LIST ht, v9Get_ofList 0 D_LIST ht,
      v9Get_ofList 0 EC_LIST ht, v9Get_ofList 0 DC_LIST ht]
  have eLDV : ∀ s < 512, ∀ r, checkRowLDV0 L_VEC D_VEC s r = checkRowLDV0F L_V9 D_V9 s r := fun s hs r => by
    unfold checkRowLDV0 checkRowLDV0F; dsimp only; refine congrArg (fun x => r.all (fun e => e.1 < 10) && x == _) ?_
    refine foldl_congr _ _ _ (fun ⟨aL, aD⟩ T hT => ?_) _
    have ⟨_, ht⟩ := free_ok U0BITS hU0.1 hU0.2 s hs T hT
    dsimp only; unfold L_VEC D_VEC L_V9 D_V9
    rw [popU_eq (by omega), v9Get_ofList 0 L_LIST ht, v9Get_ofList 0 D_LIST ht]
  have eZ : ∀ s < 512, ∀ r, checkRowZ L_VEC D_VEC s r = checkRowZF L_V9 D_V9 s r := fun s hs r => by
    unfold checkRowZ checkRowZF; dsimp only; refine congrArg (fun x => r.all (fun e => e.1 < 9) && x == _) ?_
    refine foldl_congr _ _ _ (fun ⟨aL, aD⟩ T hT => ?_) _
    have ⟨_, ht⟩ := free_ok UVBITS hUV.1 hUV.2 s hs T hT
    dsimp only; unfold L_VEC D_VEC L_V9 D_V9
    rw [popU_eq (by omega), popV_eq (by omega), v9Get_ofList 0 L_LIST ht, v9Get_ofList 0 D_LIST ht]
  have r1 := rows_g72_led; have r2 := rows_g72_ld; have r3 := rows_d4_arm; have r4 := rows_d4_ld; have r5 := rows_z
  dsimp only at r1 r2 r3 r4 r5; simp only [Bool.and_eq_true] at r1 r2 r3 r4 r5
  unfold allRowsCheck; dsimp only; simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, r1.1.2⟩, ?_⟩, ?_⟩, ?_⟩, r2.1.2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, r3.1.2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, r4.1.2⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, r5.1.2⟩, ?_⟩
  · rw [eLED 0 (by omega)]; exact r1.1.1.1
  · rw [eLED 1 (by omega)]; exact r1.1.1.2
  · exact zip_sub (checkRowLEDF L_V9 E_V9 D_V9) (checkRowLED L_VEC E_VEC D_VEC) G72_ORBS G72_ROWS_LED r1.2 eLED
  · rw [eLD 0 (by omega)]; exact r2.1.1.1
  · rw [eLD 1 (by omega)]; exact r2.1.1.2
  · exact zip_sub (checkRowLDF L_V9 D_V9) (checkRowLD L_VEC D_VEC) G72_ORBS G72_ROWS_LD r2.2 eLD
  · rw [eArm 0 (by omega)]; exact r3.1.1.1.1.1
  · rw [eArm 1 (by omega)]; exact r3.1.1.1.1.2
  · rw [eArm 2 (by omega)]; exact r3.1.1.1.2
  · rw [eArm 16 (by omega)]; exact r3.1.1.2
  · exact zip_sub (checkRowArmF L_V9 D_V9 EC_V9 DC_V9) (checkRowArm L_VEC D_VEC EC_VEC DC_VEC) D4_ORBS D4_ROWS_ARM r3.2 eArm
  · rw [eLDV 0 (by omega)]; exact r4.1.1.1.1.1
  · rw [eLDV 1 (by omega)]; exact r4.1.1.1.1.2
  · rw [eLDV 2 (by omega)]; exact r4.1.1.1.2
  · rw [eLDV 16 (by omega)]; exact r4.1.1.2
  · exact zip_sub (checkRowLDV0F L_V9 D_V9) (checkRowLDV0 L_VEC D_VEC) D4_ORBS D4_ROWS_LD r4.2 eLDV
  · rw [eZ 0 (by omega)]; exact r5.1.1.1.1.1
  · rw [eZ 1 (by omega)]; exact r5.1.1.1.1.2
  · rw [eZ 2 (by omega)]; exact r5.1.1.1.2
  · rw [eZ 16 (by omega)]; exact r5.1.1.2
  · exact zip_sub (checkRowZF L_V9 D_V9) (checkRowZ L_VEC D_VEC) D4_ORBS Z_ROWS r5.2 eZ

end C71a

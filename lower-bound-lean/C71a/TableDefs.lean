module

public import C71a.BaseEq
public import C71a.CertTable
public import C71a.Jet

@[expose] public section

namespace C71a


abbrev Vec (α : Type) : Nat → Type
  | 0 => α
  | d + 1 => Vec α d × Vec α d

def Vec.get {α : Type} : {d : Nat} → Vec α d → Nat → α
  | 0, x, _ => x
  | d + 1, p, i => if (i / 2 ^ d) % 2 == 0 then Vec.get p.1 i else Vec.get p.2 i

def Vec.ofListAux {α : Type} (defVal : α) : (d : Nat) → List α → Vec α d × List α
  | 0, [] => (defVal, [])
  | 0, x :: xs => (x, xs)
  | d + 1, xs =>
    let r1 := Vec.ofListAux defVal d xs
    let r2 := Vec.ofListAux defVal d r1.2
    ((r1.1, r2.1), r2.2)

def Vec.ofList {α : Type} (defVal : α) (d : Nat) (xs : List α) : Vec α d :=
  (Vec.ofListAux defVal d xs).1

def mkVec4 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) : Vec α 4 :=
  ((((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))), (((x8, x9), (x10, x11)), ((x12, x13), (x14, x15))))

def vecGet4 {α : Type} (v : Vec α 4) (i : Nat) : α :=
  let v3 := if i < 8 then v.1 else v.2
  let i3 := i % 8
  let v2 := if i3 < 4 then v3.1 else v3.2
  let i2 := i3 % 4
  let v1 := if i2 < 2 then v2.1 else v2.2
  if i2 % 2 == 0 then v1.1 else v1.2

def vecGet9 {α : Type} (v : Vec α 9) (i : Nat) : α := Vec.get v i

lemma vecOfListAux_spec {α : Type} (defVal : α) :
    ∀ (d : Nat) (xs : List α),
      (Vec.ofListAux defVal d xs).2 = xs.drop (2 ^ d) ∧
      ∀ i : Nat, i < 2 ^ d → Vec.get (Vec.ofListAux defVal d xs).1 i = xs.getD i defVal
  | 0, [] => ⟨rfl, fun i hi => by have : i = 0 := by omega
                                  subst this; rfl⟩
  | 0, x :: xs => ⟨rfl, fun i hi => by have : i = 0 := by omega
                                       subst this; rfl⟩
  | d + 1, xs => by
    obtain ⟨hr1, hg1⟩ := vecOfListAux_spec defVal d xs
    obtain ⟨hr2, hg2⟩ := vecOfListAux_spec defVal d (Vec.ofListAux defVal d xs).2
    constructor
    · simp only [Vec.ofListAux]; rw [hr2, hr1, List.drop_drop, Nat.pow_succ, Nat.mul_two]
    · intro i hi
      simp only [Vec.ofListAux, Vec.get]
      have hpow : 0 < 2 ^ d := Nat.two_pow_pos d
      have hi2 : i < 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two] at hi; exact hi
      by_cases hlt : i < 2 ^ d
      · have hq : (i / 2 ^ d) % 2 = 0 := by rw [Nat.div_eq_of_lt hlt]
        simp only [hq, beq_self_eq_true, ↓reduceIte]; exact hg1 i hlt
      · have hq1 : i / 2 ^ d = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        simp only [hq1, show (1 % 2 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have hget : Vec.get (Vec.ofListAux defVal d (Vec.ofListAux defVal d xs).2).1 i =
            Vec.get (Vec.ofListAux defVal d (Vec.ofListAux defVal d xs).2).1 (i - 2 ^ d) := by
          have hmod : ∀ (k : Nat) (v : Vec α k) (a b : Nat), a % 2 ^ k = b % 2 ^ k → Vec.get v a = Vec.get v b := by
            intro k; induction k with
            | zero => intros; rfl
            | succ k ih =>
              intro v a b hab
              simp only [Vec.get]
              have hbit : (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2 := by
                have hf : ∀ n : Nat, (n / 2 ^ k) % 2 = (n % (2 ^ k * 2)) / 2 ^ k % 2 := fun n => by
                  have h := Nat.div_add_mod n (2 ^ k * 2)
                  have h3 : n / 2 ^ k = 2 * (n / (2 ^ k * 2)) + (n % (2 ^ k * 2)) / 2 ^ k := by
                    conv_lhs => rw [← h]
                    rw [show 2 ^ k * 2 * (n / (2 ^ k * 2)) = 2 ^ k * (2 * (n / (2 ^ k * 2))) by ring,
                        Nat.mul_add_div (Nat.two_pow_pos k)]
                  rw [h3, Nat.mul_add_mod]
                rw [Nat.pow_succ] at hab; rw [hf a, hf b, hab]
              rw [hbit]
              have hlo : a % 2 ^ k = b % 2 ^ k := by
                have h1 := Nat.mod_mod_of_dvd a (dvd_mul_right (2 ^ k) 2)
                have h2 := Nat.mod_mod_of_dvd b (dvd_mul_right (2 ^ k) 2)
                rw [← Nat.pow_succ] at h1 h2; rw [← h1, ← h2, hab]
              split <;> exact ih _ a b hlo
          apply hmod d; conv_lhs => rw [show i = (i - 2 ^ d) + 2 ^ d by omega]
          rw [Nat.add_mod_right]
        rw [hget, hg2 (i - 2 ^ d) (by omega), hr1]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show 2 ^ d + (i - 2 ^ d) = i by omega]

lemma vecOfList_get {α : Type} (defVal : α) (d : Nat) (xs : List α) {i : Nat} (hi : i < 2 ^ d) :
    Vec.get (Vec.ofList defVal d xs) i = xs.getD i defVal :=
  (vecOfListAux_spec defVal d xs).2 i hi

def maskToFinset (n : Nat) : Finset (Fin 9) :=
  Finset.univ.filter (fun i : Fin 9 => natToBits n i)

def finsetToMask (S : Finset (Fin 9)) : Nat :=
  bitsToNat (fun i => decide (i ∈ S))

lemma finsetToMask_lt (S : Finset (Fin 9)) : finsetToMask S < 512 := bitsToNat_lt _

lemma bitsToNat_natToBits_check :
    (List.range 512).all (fun n => bitsToNat (natToBits n) == n) = true := by decide +kernel

lemma bitsToNat_natToBits {n : Nat} (hn : n < 512) : bitsToNat (natToBits n) = n :=
  beq_iff_eq.mp (List.all_eq_true.mp bitsToNat_natToBits_check n (List.mem_range.mpr hn))

lemma maskToFinset_finsetToMask (S : Finset (Fin 9)) : maskToFinset (finsetToMask S) = S := by
  ext i; simp only [maskToFinset, finsetToMask, Finset.mem_filter, Finset.mem_univ, true_and,
    natToBits_bitsToNat, decide_eq_true_eq]

lemma finsetToMask_maskToFinset {n : Nat} (hn : n < 512) : finsetToMask (maskToFinset n) = n := by
  unfold finsetToMask maskToFinset
  have h : (fun i : Fin 9 => decide (i ∈ Finset.univ.filter (fun j => natToBits n j))) = natToBits n := by
    funext i; simp
  rw [h, bitsToNat_natToBits hn]

lemma maskToFinset_0 : maskToFinset 0 = ∅ := by decide
lemma maskToFinset_1 : maskToFinset 1 = {0} := by decide
lemma maskToFinset_2 : maskToFinset 2 = {1} := by decide
lemma maskToFinset_16 : maskToFinset 16 = {4} := by decide

lemma finsetToMask_empty : finsetToMask ∅ = 0 := by decide

def hasBit (n k : Nat) : Bool := (n / 2 ^ k) % 2 == 1

def fwht : Nat → List Int → List Int
  | 0, xs => xs
  | d + 1, xs =>
    let h := 2 ^ d
    let a0 := xs.take h
    let a1 := xs.drop h
    fwht d (List.zipWith (· + ·) a0 a1) ++ fwht d (List.zipWith (fun u v => v - u) a0 a1)

def walshInt (d s m : Nat) : Int :=
  match d with
  | 0 => 1
  | k + 1 => walshInt k s m * if hasBit s k then (if hasBit m k then 1 else -1) else 1

lemma fwht_len : ∀ (d : Nat) (xs : List Int), xs.length = 2 ^ d → (fwht d xs).length = 2 ^ d
  | 0, xs, h => h
  | d + 1, xs, h => by
    simp only [fwht, List.length_append]
    have h0 : (xs.take (2 ^ d)).length = 2 ^ d := by simp [h, Nat.pow_succ]
    have h1 : (xs.drop (2 ^ d)).length = 2 ^ d := by simp [h, Nat.pow_succ]; omega
    rw [fwht_len d _ (by simp [h0, h1]), fwht_len d _ (by simp [h0, h1]), Nat.pow_succ, Nat.mul_two]

lemma fwht_get : ∀ (d : Nat) (xs : List Int), xs.length = 2 ^ d →
    ∀ s : Nat, s < 2 ^ d →
      (fwht d xs).getD s 0 = ∑ m ∈ Finset.range (2 ^ d), xs.getD m 0 * walshInt d s m
  | 0, xs, h, s, hs => by
    have : s = 0 := by omega
    subst this; cases xs with
    | nil => simp at h
    | cons x tl => simp [fwht, walshInt]
  | d + 1, xs, h, s, hs => by
    set h2 := 2 ^ d
    have ha0 : (xs.take h2).length = h2 := by simp [h, h2, Nat.pow_succ]
    have ha1 : (xs.drop h2).length = h2 := by simp [h, h2, Nat.pow_succ]; omega
    have hlp : (List.zipWith (· + ·) (xs.take h2) (xs.drop h2)).length = h2 := by simp [ha0, ha1]
    have hlm : (List.zipWith (fun u v => v - u) (xs.take h2) (xs.drop h2)).length = h2 := by simp [ha0, ha1]
    have hget_zip : ∀ (op : Int → Int → Int) (m : Nat), m < h2 →
        (List.zipWith op (xs.take h2) (xs.drop h2)).getD m 0 = op (xs.getD m 0) (xs.getD (m + h2) 0) := by
      intro op m hm
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_take_of_lt hm,
        List.getElem?_drop, show h2 + m = m + h2 by omega]
      have h1 : m < xs.length := by rw [h, Nat.pow_succ]; omega
      have h2' : m + h2 < xs.length := by rw [h, Nat.pow_succ]; omega
      simp [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2']
    have hsum_split : ∀ f : Nat → Int,
        ∑ m ∈ Finset.range (2 ^ (d + 1)), f m = ∑ m ∈ Finset.range h2, (f m + f (m + h2)) := by
      intro f; rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add, Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro m _; rw [Nat.add_comm]
    have hwi_mod : ∀ (a b c : Nat), a % 2 ^ d = b % 2 ^ d → walshInt d a c = walshInt d b c := by
      clear * -; intro a b c hab; induction d with
      | zero => rfl
      | succ k ih =>
        simp only [walshInt]
        have hlo : a % 2 ^ k = b % 2 ^ k := by
          have h1 := Nat.mod_mod_of_dvd a (dvd_mul_right (2 ^ k) 2)
          have h2 := Nat.mod_mod_of_dvd b (dvd_mul_right (2 ^ k) 2)
          rw [← Nat.pow_succ] at h1 h2; rw [← h1, ← h2, hab]
        have hbk : hasBit a k = hasBit b k := by
          unfold hasBit
          have hf : ∀ n : Nat, (n / 2 ^ k) % 2 = (n % (2 ^ k * 2)) / 2 ^ k % 2 := fun n => by
            have h := Nat.div_add_mod n (2 ^ k * 2)
            have h3 : n / 2 ^ k = 2 * (n / (2 ^ k * 2)) + (n % (2 ^ k * 2)) / 2 ^ k := by
              conv_lhs => rw [← h]
              rw [show 2 ^ k * 2 * (n / (2 ^ k * 2)) = 2 ^ k * (2 * (n / (2 ^ k * 2))) by ring,
                  Nat.mul_add_div (Nat.two_pow_pos k)]
            rw [h3, Nat.mul_add_mod]
          rw [Nat.pow_succ] at hab; rw [hf a, hf b, hab]
        rw [ih hlo, hbk]
    have hwi_mod2 : ∀ (a b c : Nat), b % 2 ^ d = c % 2 ^ d → walshInt d a b = walshInt d a c := by
      clear * -; intro a b c hbc; induction d with
      | zero => rfl
      | succ k ih =>
        simp only [walshInt]
        have hlo : b % 2 ^ k = c % 2 ^ k := by
          have h1 := Nat.mod_mod_of_dvd b (dvd_mul_right (2 ^ k) 2)
          have h2 := Nat.mod_mod_of_dvd c (dvd_mul_right (2 ^ k) 2)
          rw [← Nat.pow_succ] at h1 h2; rw [← h1, ← h2, hbc]
        have hbk : hasBit b k = hasBit c k := by
          unfold hasBit
          have hf : ∀ n : Nat, (n / 2 ^ k) % 2 = (n % (2 ^ k * 2)) / 2 ^ k % 2 := fun n => by
            have h := Nat.div_add_mod n (2 ^ k * 2)
            have h3 : n / 2 ^ k = 2 * (n / (2 ^ k * 2)) + (n % (2 ^ k * 2)) / 2 ^ k := by
              conv_lhs => rw [← h]
              rw [show 2 ^ k * 2 * (n / (2 ^ k * 2)) = 2 ^ k * (2 * (n / (2 ^ k * 2))) by ring,
                  Nat.mul_add_div (Nat.two_pow_pos k)]
            rw [h3, Nat.mul_add_mod]
          rw [Nat.pow_succ] at hbc; rw [hf b, hf c, hbc]
        rw [ih hlo, hbk]
    have hpos : 0 < h2 := Nat.two_pow_pos d
    simp only [fwht]; rw [hsum_split]
    by_cases hlt : s < h2
    · have hl : (fwht d (List.zipWith (· + ·) (xs.take h2) (xs.drop h2))).length = h2 := fwht_len d _ hlp
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact hlt), ← List.getD_eq_getElem?_getD,
          fwht_get d _ hlp s hlt]
      apply Finset.sum_congr rfl; intro m hm
      have hml : m < h2 := Finset.mem_range.mp hm
      have hbs : hasBit s d = false := by unfold hasBit; rw [Nat.div_eq_of_lt hlt]; decide
      rw [hget_zip _ m hml]; simp only [walshInt, hbs, Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [hwi_mod2 s (m + h2) m (by simp [h2])]; ring
    · have hl : (fwht d (List.zipWith (· + ·) (xs.take h2) (xs.drop h2))).length = h2 := fwht_len d _ hlp
      have hs2 : s - h2 < h2 := by rw [Nat.pow_succ] at hs; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl, ← List.getD_eq_getElem?_getD,
          fwht_get d _ hlm (s - h2) hs2]
      apply Finset.sum_congr rfl; intro m hm
      have hml : m < h2 := Finset.mem_range.mp hm
      have hbs : hasBit s d = true := by
        unfold hasBit; rw [show s / h2 = 1 by apply Nat.div_eq_of_lt_le <;> omega]; decide
      have hbm0 : hasBit m d = false := by unfold hasBit; rw [Nat.div_eq_of_lt hml]; decide
      have hbm1 : hasBit (m + h2) d = true := by
        unfold hasBit; rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hml]; decide
      rw [hget_zip _ m hml]; simp only [walshInt, hbs, hbm0, hbm1, ↓reduceIte, Bool.false_eq_true]
      rw [hwi_mod (s - h2) s m (by
            have he : s = (s - h2) + 2 ^ d := by dsimp only [h2] at hlt ⊢; omega
            conv_rhs => rw [he]
            rw [Nat.add_mod_right]),
          hwi_mod2 s (m + h2) m (by simp [h2])]; ring

def lListCheck : Bool :=
  (fwht 9 ((List.range 512).map fun m => coreL (natToBits m))) == L_LIST.map (fun x => 2 * x)

lemma lListCheck_ok : lListCheck = true := by decide +kernel

def isV (i : Fin 9) : Bool := i == 4 || i == 5 || i == 7 || i == 8

def edgeProdInt (i : Fin 9) (s : Nat) : Int :=
  (List.finRange 9).foldl (fun acc j =>
    if j != i && hasBit s j.val then acc * (if edgeBit i j then 1 else -1) else acc) 1

def eInt (s : Nat) : Int :=
  (List.finRange 9).foldl (fun acc i => if hasBit s i.val then acc else acc + edgeProdInt i s) 0

def dInt (s : Nat) : Int :=
  (List.finRange 9).foldl (fun acc i => if hasBit s i.val then acc + edgeProdInt i s else acc) 0

def ecInt (s : Nat) : Int :=
  (List.finRange 9).foldl (fun acc i => if isV i && !hasBit s i.val then acc + edgeProdInt i s else acc) 0

def dcInt (s : Nat) : Int :=
  (List.finRange 9).foldl (fun acc i => if isV i && hasBit s i.val then acc + edgeProdInt i s else acc) 0

lemma edgeProdInt_eq (i : Fin 9) (S : Finset (Fin 9)) :
    (edgeProdInt i (finsetToMask S) : ℝ) = ∏ j ∈ S.erase i, edgeSign i j := by
  have hbit : ∀ j : Fin 9, hasBit (finsetToMask S) j.val = decide (j ∈ S) := fun j => by
    have := congrFun (natToBits_bitsToNat (fun k : Fin 9 => decide (k ∈ S))) j
    exact this
  have haux : ∀ (l : List (Fin 9)), l.Nodup →
      ∀ (a : Int),
        ((l.foldl (fun acc j => if j != i && decide (j ∈ S) then acc * (if edgeBit i j then 1 else -1) else acc) a : Int) : ℝ) =
        (a : ℝ) * ∏ j ∈ l.toFinset.filter (fun j => j ∈ S.erase i), edgeSign i j := by
    intro l; induction l with
    | nil => intro _ a; simp
    | cons x xs ih =>
      intro hnd a
      obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih hnd']
      have hnot : x ∉ xs.toFinset.filter (fun j => j ∈ S.erase i) := by
        simp [hxn]
      by_cases hx : x ≠ i ∧ x ∈ S
      · have hb : (x != i && decide (x ∈ S)) = true := by simp [hx.1, hx.2]
        have hf : (x :: xs).toFinset.filter (fun j => j ∈ S.erase i) =
            insert x (xs.toFinset.filter (fun j => j ∈ S.erase i)) := by
          ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | h1, h2, h3⟩
            · left; rfl
            · exact Or.inr ⟨h1, h2, h3⟩
          · rintro (rfl | ⟨h1, h2, h3⟩)
            · exact ⟨Or.inl rfl, hx.1, hx.2⟩
            · exact ⟨Or.inr h1, h2, h3⟩
        simp only [hb, ↓reduceIte, hf, Finset.prod_insert hnot, Int.cast_mul]
        cases he : edgeBit i x <;> simp [he, edgeSign, boolSign]
      · have hb : (x != i && decide (x ∈ S)) = false := by
          cases h1 : (x != i) <;> simp_all
        have hf : (x :: xs).toFinset.filter (fun j => j ∈ S.erase i) =
            xs.toFinset.filter (fun j => j ∈ S.erase i) := by
          ext j; simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | h1, h2, h3⟩
            · exact absurd ⟨h2, h3⟩ hx
            · exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr h1, h2, h3⟩
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hf]
  unfold edgeProdInt; simp_rw [hbit]
  rw [haux (List.finRange 9) (List.nodup_finRange 9) 1, Int.cast_one, one_mul]
  congr 1; ext j; simp

lemma foldl_add_fin9 (p : Fin 9 → Bool) (f : Fin 9 → Int) :
    ((List.foldl (fun (acc : Int) i => if p i then acc + f i else acc) 0 (List.finRange 9) : Int) : ℝ) =
    ∑ i : Fin 9, if p i then (f i : ℝ) else 0 := by
  have haux : ∀ (l : List (Fin 9)), l.Nodup → ∀ (a : Int),
      ((l.foldl (fun acc i => if p i then acc + f i else acc) a : Int) : ℝ) =
      (a : ℝ) + ∑ i ∈ l.toFinset, if p i then (f i : ℝ) else 0 := by
    intro l; induction l with
    | nil => intro _ a; simp
    | cons x xs ih =>
      intro hnd a; obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.foldl_cons, ih hnd', List.toFinset_cons, Finset.sum_insert (by simp [hxn])]
      cases p x <;> simp; ring
  rw [haux (List.finRange 9) (List.nodup_finRange 9) 0, Int.cast_zero, zero_add]
  congr 1

lemma coreCond_fourier (cE cD cEc cDc : ℝ) (S : Finset (Fin 9)) :
    let t : Fin 9 → ℝ := fun i => cE + if isV i then cEc else 0
    let a : Fin 9 → ℝ := fun i => cD + if isV i then cDc else 0
    let s := finsetToMask S
    fourierCoeffReal (coreCond t a) S =
      ((L_LIST.getD s 0 : ℝ) + cE * (eInt s : ℝ) + cD * (dInt s : ℝ) +
       cEc * (ecInt s : ℝ) + cDc * (dcInt s : ℝ)) / 256 := by
  intro t a s
  have hbit : ∀ i : Fin 9, hasBit s i.val = decide (i ∈ S) := fun i =>
    congrFun (natToBits_bitsToNat (fun k : Fin 9 => decide (k ∈ S))) i
  have hL : fourierCoeffReal (fun z => (coreL z : ℝ)) S = (L_LIST.getD s 0 : ℝ) / 256 := by
    have hck := beq_iff_eq.mp lListCheck_ok
    have hgt := fwht_get 9 ((List.range 512).map fun m => coreL (natToBits m)) (by simp) s (finsetToMask_lt S)
    have h1 := congrArg (fun l : List Int => l.getD s 0) hck
    have hlen : s < L_LIST.length := by
      have : L_LIST.length = 512 := by decide +kernel
      linarith [finsetToMask_lt S]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen] at h1
    dsimp only [Option.map_some, Option.getD_some] at h1
    have hsum_eq : (2 : ℝ) * (L_LIST.getD s 0 : ℝ) = ∑ z : Fin 9 → Bool, (coreL z : ℝ) * walshCharOn S z := by
      have h2 : (2 * L_LIST.getD s 0 : Int) = ∑ m ∈ Finset.range 512, coreL (natToBits m) * walshInt 9 s m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some, ← h1, ← List.getD_eq_getElem?_getD, hgt]
        apply Finset.sum_congr rfl; intro m hm
        have hml : m < 512 := Finset.mem_range.mp hm
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hml]
      have h2r : (2 : ℝ) * (L_LIST.getD s 0 : ℝ) = ∑ m ∈ Finset.range 512, (coreL (natToBits m) : ℝ) * (walshInt 9 s m : ℝ) := by
        exact_mod_cast h2
      rw [h2r]; symm
      refine Finset.sum_bij (fun z _ => bitsToNat z) (fun z _ => Finset.mem_range.mpr (bitsToNat_lt z)) ?_ ?_ ?_
      · intro z1 _ z2 _ he; rw [← natToBits_bitsToNat z1, ← natToBits_bitsToNat z2, he]
      · intro m hm; exact ⟨natToBits m, Finset.mem_univ _, bitsToNat_natToBits (Finset.mem_range.mp hm)⟩
      · intro z _; rw [natToBits_bitsToNat]
        have hw : ∀ (k : Nat) (hk : k ≤ 9),
            (walshInt k s (bitsToNat z) : ℝ) = ∏ j ∈ Finset.univ.filter (fun j : Fin 9 => j.val < k ∧ j ∈ S), boolSign (z j) := by
          intro k; induction k with
          | zero => intro _; simp [walshInt]
          | succ k ih =>
            intro hk; simp only [walshInt, Int.cast_mul, ih (by omega)]
            set jk : Fin 9 := ⟨k, hk⟩
            have hbz : hasBit (bitsToNat z) k = z jk := congrFun (natToBits_bitsToNat z) jk
            have hbs : hasBit s k = decide (jk ∈ S) := hbit jk
            rw [hbz, hbs]
            by_cases hjk : jk ∈ S
            · have hf : Finset.univ.filter (fun j : Fin 9 => j.val < k + 1 ∧ j ∈ S) =
                  insert jk (Finset.univ.filter (fun j : Fin 9 => j.val < k ∧ j ∈ S)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jk]
                constructor
                · rintro ⟨h1, h2⟩; by_cases he : j.val = k
                  · left; exact Fin.ext he
                  · exact Or.inr ⟨by omega, h2⟩
                · rintro (rfl | ⟨h1, h2⟩)
                  · exact ⟨Nat.lt_succ_self k, hjk⟩
                  · exact ⟨by omega, h2⟩
              have hnotm : jk ∉ Finset.univ.filter (fun j : Fin 9 => j.val < k ∧ j ∈ S) := by
                simp [jk]
              simp only [hf, Finset.prod_insert hnotm, hjk, decide_true, ↓reduceIte]
              cases z jk <;> simp [boolSign]
            · have hf : Finset.univ.filter (fun j : Fin 9 => j.val < k + 1 ∧ j ∈ S) =
                  Finset.univ.filter (fun j : Fin 9 => j.val < k ∧ j ∈ S) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
                  by_contra hge
                  have he : jk = j := Fin.ext (by dsimp [jk]; omega)
                  exact hjk (he.symm ▸ h2)
                · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              simp only [hf, hjk, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_one, mul_one]
        have hw9 := hw 9 le_rfl
        have hwe : walshCharOn S z = (walshInt 9 s (bitsToNat z) : ℝ) := by
          rw [hw9]; unfold walshCharOn
          exact Finset.prod_congr (by ext j; simp) (fun _ _ => rfl)
        rw [hwe]
    unfold fourierCoeffReal; rw [← hsum_eq, Fintype.card_fin]; ring
  have hEi : ∀ i : Fin 9, fourierCoeffReal (indEdgeR i) S =
      (if hasBit s i.val then 0 else (edgeProdInt i s : ℝ)) / 256 := by
    intro i; rw [← fhatB_zero, fhatB_indEdge vb0 i S, hbit i, edgeProdInt_eq i S]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceIte, decide_false, Bool.false_eq_true, edgeQ, Finset.erase_eq_of_notMem hi]
      simp only [mul_zero, add_zero, Finset.prod_const_one, mul_one, bitChi, sub_zero, sq,
        Real.sqrt_one, div_one, edgeSign]; ring
  have hDi : ∀ i : Fin 9, fourierCoeffReal (fun z => indEdgeR i z * boolSign (z i)) S =
      (if hasBit s i.val then (edgeProdInt i s : ℝ) else 0) / 256 := by
    intro i; rw [← fhatB_zero]
    have hc := fhatB_indEdge_mul_coord vb0 i 0 1 S
    simp only [zero_add, mul_one] at hc
    rw [hc, fhatB_indEdge vb0 i (S.erase i), hbit i, edgeProdInt_eq i S]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, decide_true, Finset.notMem_erase, edgeQ,
        mul_zero, add_zero, Finset.prod_const_one, mul_one, bitChi, sub_zero, sq, Real.sqrt_one,
        div_one, edgeSign]; ring
    · simp [hi]
  rw [← fhatB_zero]; unfold coreCond; rw [fhatB_add, fhatB_sum, fhatB_zero, hL]
  have hpt : ∀ i : Fin 9, fhatB (fun _ => 0) (fun z => indEdgeR i z * (t i + a i * boolSign (z i))) S =
      (t i * (if hasBit s i.val then 0 else (edgeProdInt i s : ℝ)) +
       a i * (if hasBit s i.val then (edgeProdInt i s : ℝ) else 0)) / 256 := by
    intro i
    have hrew : (fun z => indEdgeR i z * (t i + a i * boolSign (z i))) =
        (fun z => t i * indEdgeR i z + a i * (indEdgeR i z * boolSign (z i))) := by funext z; ring
    rw [hrew, fhatB_add, fhatB_smul, fhatB_smul, fhatB_zero, fhatB_zero, hEi i, hDi i]; ring
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.sum_div, ← add_div]
  congr 1
  have he_eq : (eInt s : ℝ) = ∑ i : Fin 9, if !hasBit s i.val then (edgeProdInt i s : ℝ) else 0 := by
    unfold eInt
    have hf : (fun (acc : Int) (i : Fin 9) => if hasBit s i.val then acc else acc + edgeProdInt i s) =
        (fun (acc : Int) (i : Fin 9) => if !hasBit s i.val then acc + edgeProdInt i s else acc) := by
      funext acc i; cases hasBit s i.val <;> rfl
    rw [hf]; exact foldl_add_fin9 (fun i => !hasBit s i.val) (fun i => edgeProdInt i s)
  have hd_eq : (dInt s : ℝ) = ∑ i : Fin 9, if hasBit s i.val then (edgeProdInt i s : ℝ) else 0 :=
    foldl_add_fin9 _ _
  have hec_eq : (ecInt s : ℝ) = ∑ i : Fin 9, if isV i && !hasBit s i.val then (edgeProdInt i s : ℝ) else 0 :=
    foldl_add_fin9 _ _
  have hdc_eq : (dcInt s : ℝ) = ∑ i : Fin 9, if isV i && hasBit s i.val then (edgeProdInt i s : ℝ) else 0 :=
    foldl_add_fin9 _ _
  rw [he_eq, hd_eq, hec_eq, hdc_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      add_assoc, add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _
  simp only [t, a]; cases hasBit s i.val <;> cases isV i <;> simp <;> ring

def d4Fun (k : Nat) (i : Fin 9) : Fin 9 :=
  let sr := 1 + k % 2
  let sc := 1 + (k / 2) % 2
  let r0 := (sr * (i.val / 3)) % 3
  let c0 := (sc * (i.val % 3)) % 3
  if (k / 4) % 2 == 1 then ⟨3 * c0 + r0, by omega⟩ else ⟨3 * r0 + c0, by omega⟩

def transFun (dr dc : Nat) (i : Fin 9) : Fin 9 :=
  ⟨3 * ((i.val / 3 + dr) % 3) + (i.val % 3 + dc) % 3, by omega⟩

def g72Fun (g : Nat) (i : Fin 9) : Fin 9 :=
  transFun (g / 24) ((g % 24) / 8) (d4Fun (g % 8) i)

def permMask (f : Fin 9 → Fin 9) (s : Nat) : Nat :=
  (List.finRange 9).foldl (fun acc i => if hasBit s i.val then acc + 2 ^ (f i).val else acc) 0

def bias3 (x0 xU xV : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 then x0 else if isV i then xV else xU

lemma d4_bij_check :
    (List.range 8).all (fun k =>
      ((List.finRange 9).map (d4Fun k)).Nodup &&
      d4Fun k 0 == 0 &&
      (List.finRange 9).all (fun i => isV (d4Fun k i) == isV i)) = true := by decide +kernel

lemma trans_bij_check :
    (List.range 3).all (fun dr => (List.range 3).all (fun dc =>
      ((List.finRange 9).map (transFun dr dc)).Nodup)) = true := by decide +kernel

def L_VEC : Vec Int 9 := Vec.ofList 0 9 L_LIST
def E_VEC : Vec Int 9 := Vec.ofList 0 9 E_LIST
def D_VEC : Vec Int 9 := Vec.ofList 0 9 D_LIST
def EC_VEC : Vec Int 9 := Vec.ofList 0 9 EC_LIST
def DC_VEC : Vec Int 9 := Vec.ofList 0 9 DC_LIST

def checkEDSlice (lo : Nat) : Bool :=
  let ev := E_VEC; let dv := D_VEC; let ecv := EC_VEC; let dcv := DC_VEC
  (List.range 64).all fun j =>
    let s := lo + j
    eInt s == Vec.get ev s && dInt s == Vec.get dv s &&
    ecInt s == Vec.get ecv s && dcInt s == Vec.get dcv s


def invCheck : Bool :=
  let lv := L_VEC; let ev := E_VEC; let dv := D_VEC; let ecv := EC_VEC; let dcv := DC_VEC
  (List.range 8).all (fun k =>
    (List.range 512).all (fun s =>
      let ns := permMask (d4Fun k) s
      Vec.get lv ns == Vec.get lv s && Vec.get ev ns == Vec.get ev s &&
      Vec.get dv ns == Vec.get dv s && Vec.get ecv ns == Vec.get ecv s &&
      Vec.get dcv ns == Vec.get dcv s)) &&
  (List.range 3).all (fun dr => (List.range 3).all (fun dc =>
    (List.range 512).all (fun s =>
      let ns := permMask (transFun dr dc) s
      Vec.get lv ns == Vec.get lv s && Vec.get ev ns == Vec.get ev s &&
      Vec.get dv ns == Vec.get dv s)))


def popcnt9 (s : Nat) : Nat :=
  (List.finRange 9).foldl (fun acc i => if hasBit s i.val then acc + 1 else acc) 0

def popcntU (s : Nat) : Nat :=
  (List.finRange 9).foldl (fun acc i => if i != 0 && !isV i && hasBit s i.val then acc + 1 else acc) 0

def popcntV (s : Nat) : Nat :=
  (List.finRange 9).foldl (fun acc i => if isV i && hasBit s i.val then acc + 1 else acc) 0

def orbitsCheck : Bool :=
  let r72 := Vec.ofList 0 9 REP72_LIST
  let g72 := Vec.ofList 0 9 G72_OF_LIST
  let r8 := Vec.ofList 0 9 REP8_LIST
  let g8 := Vec.ofList 0 9 G8_OF_LIST
  (G72_ORBS.map Prod.fst).Nodup &&
  (D4_ORBS.map Prod.fst).Nodup &&
  ((List.range 511).all fun s0 =>
    let s := s0 + 1
    let r := Vec.get r72 s; let g := Vec.get g72 s
    g < 72 && permMask (g72Fun g) r == s && G72_ORBS.any (fun o => o.1 == r)) &&
  (G72_ORBS.all fun (r, mult, sz, _) =>
    r < 512 && 0 < r && sz == popcnt9 r &&
    mult == (List.range 511).foldl (fun acc s0 => if Vec.get r72 (s0 + 1) == r then acc + 1 else acc) 0) &&
  ((List.range 511).all fun s0 =>
    let s := s0 + 1
    let r := Vec.get r8 s; let k := Vec.get g8 s
    k < 8 && permMask (d4Fun k) r == s && D4_ORBS.any (fun o => o.1 == r)) &&
  (D4_ORBS.all fun (r, mult, h0, nU, nV, _) =>
    r < 512 && 0 < r && h0 == (r % 2) && nU == popcntU r && nV == popcntV r &&
    mult == (List.range 511).foldl (fun acc s0 => if Vec.get r8 (s0 + 1) == r then acc + 1 else acc) 0)


def submasksOf (bits : List Nat) (cur : Nat) : List Nat :=
  match bits with
  | [] => [cur]
  | b :: bs => submasksOf bs cur ++ submasksOf bs (cur + 2 ^ b)

def freeBits (allowed : List Nat) (s : Nat) : List Nat :=
  allowed.filter (fun b => !hasBit s b)

def ALL9 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def U0BITS : List Nat := [0, 1, 2, 3, 6]
def UVBITS : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

def addBin (k : Nat) (v : Int) (arr : List Int) : List Int :=
  match k, arr with
  | _, [] => []
  | 0, x :: xs => (x + v) :: xs
  | k + 1, x :: xs => x :: addBin k v xs

def checkRowLED (lv ev dv : Vec Int 9) (s : Nat) (row : RowLED) : Bool :=
  let ts := submasksOf (freeBits ALL9 s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aE, aD) T =>
    let d := popcnt9 (T - s)
    (addBin d (Vec.get lv T) aL, addBin d (Vec.get ev T) aE, addBin d (Vec.get dv T) aD)) (z10, z10, z10)
  let got := row.foldl (fun (aL, aE, aD) (d, l, e, dd) =>
    (addBin d l aL, addBin d e aE, addBin d dd aD)) (z10, z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

def checkRowLD (lv dv : Vec Int 9) (s : Nat) (row : RowLD) : Bool :=
  let ts := submasksOf (freeBits ALL9 s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aD) T =>
    let d := popcnt9 (T - s)
    (addBin d (Vec.get lv T) aL, addBin d (Vec.get dv T) aD)) (z10, z10)
  let got := row.foldl (fun (aL, aD) (d, l, dd) => (addBin d l aL, addBin d dd aD)) (z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

def checkRowArm (lv dv ecv dcv : Vec Int 9) (s : Nat) (row : RowArm) : Bool :=
  let ts := submasksOf (freeBits U0BITS s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aD, aEc, aDc) T =>
    let diff := T - s
    let d := (diff % 2) * 5 + popcntU diff
    (addBin d (Vec.get lv T) aL, addBin d (Vec.get dv T) aD,
     addBin d (Vec.get ecv T) aEc, addBin d (Vec.get dcv T) aDc)) (z10, z10, z10, z10)
  let got := row.foldl (fun (aL, aD, aEc, aDc) (d, l, dd, ec, dc) =>
    (addBin d l aL, addBin d dd aD, addBin d ec aEc, addBin d dc aDc)) (z10, z10, z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

def checkRowLDV0 (lv dv : Vec Int 9) (s : Nat) (row : RowLD) : Bool :=
  let ts := submasksOf (freeBits U0BITS s) s
  let z10 : List Int := List.replicate 10 0
  let exp := ts.foldl (fun (aL, aD) T =>
    let diff := T - s
    let d := (diff % 2) * 5 + popcntU diff
    (addBin d (Vec.get lv T) aL, addBin d (Vec.get dv T) aD)) (z10, z10)
  let got := row.foldl (fun (aL, aD) (d, l, dd) => (addBin d l aL, addBin d dd aD)) (z10, z10)
  row.all (fun e => e.1 < 10) && exp == got

def checkRowZ (lv dv : Vec Int 9) (s : Nat) (row : RowLD) : Bool :=
  let ts := submasksOf (freeBits UVBITS s) s
  let z9 : List Int := List.replicate 9 0
  let exp := ts.foldl (fun (aL, aD) T =>
    let diff := T - s
    let u := popcntU diff; let v := popcntV diff
    let sgn : Int := if v % 2 == 1 then -1 else 1
    (addBin (u + v) (sgn * Vec.get lv T) aL, addBin (u + v) (sgn * Vec.get dv T) aD)) (z9, z9)
  let got := row.foldl (fun (aL, aD) (d, l, dd) => (addBin d l aL, addBin d dd aD)) (z9, z9)
  row.all (fun e => e.1 < 9) && exp == got

def allRowsCheck : Bool :=
  let lv := L_VEC; let ev := E_VEC; let dv := D_VEC; let ecv := EC_VEC; let dcv := DC_VEC
  checkRowLED lv ev dv 0 G72_U_LED &&
  checkRowLED lv ev dv 1 G72_P_LED &&
  G72_ROWS_LED.length == G72_ORBS.length &&
  (List.zipWith (fun o r => checkRowLED lv ev dv o.1 r) G72_ORBS G72_ROWS_LED).all id &&
  checkRowLD lv dv 0 G72_U_LD &&
  checkRowLD lv dv 1 G72_P_LD &&
  G72_ROWS_LD.length == G72_ORBS.length &&
  (List.zipWith (fun o r => checkRowLD lv dv o.1 r) G72_ORBS G72_ROWS_LD).all id &&
  checkRowArm lv dv ecv dcv 0 D4_U_ARM &&
  checkRowArm lv dv ecv dcv 1 D4_P0_ARM &&
  checkRowArm lv dv ecv dcv 2 D4_P1_ARM &&
  checkRowArm lv dv ecv dcv 16 D4_P4_ARM &&
  D4_ROWS_ARM.length == D4_ORBS.length &&
  (List.zipWith (fun o r => checkRowArm lv dv ecv dcv o.1 r) D4_ORBS D4_ROWS_ARM).all id &&
  checkRowLDV0 lv dv 0 D4_U_LD &&
  checkRowLDV0 lv dv 1 D4_P0_LD &&
  checkRowLDV0 lv dv 2 D4_P1_LD &&
  checkRowLDV0 lv dv 16 D4_P4_LD &&
  D4_ROWS_LD.length == D4_ORBS.length &&
  (List.zipWith (fun o r => checkRowLDV0 lv dv o.1 r) D4_ORBS D4_ROWS_LD).all id &&
  checkRowZ lv dv 0 Z_U_ROW &&
  checkRowZ lv dv 1 Z_P0_ROW &&
  checkRowZ lv dv 2 Z_P1_ROW &&
  checkRowZ lv dv 16 Z_P4_ROW &&
  Z_ROWS.length == D4_ORBS.length &&
  (List.zipWith (fun o r => checkRowZ lv dv o.1 r) D4_ORBS Z_ROWS).all id


def pairKeysCheck : Bool :=
  let lv := L_VEC; let dv := D_VEC
  PAIR_KEYS.length == 12 &&
  G72_ORBS.all (fun (r, _, _, ki) =>
    let l := Vec.get lv r; let d := Vec.get dv r
    if ki == 12 then l == 0 && d == 0
    else ki < 12 &&
      let (kl, kd) := PAIR_KEYS.getD ki (0, 0)
      (l == kl && d == kd) || (l == -kl && d == -kd)) &&
  D4_ORBS.all (fun (r, _, _, _, _, ki) =>
    let l := Vec.get lv r; let d := Vec.get dv r
    if ki == 12 then l == 0 && d == 0
    else ki < 12 &&
      let (kl, kd) := PAIR_KEYS.getD ki (0, 0)
      (l == kl && d == kd) || (l == -kl && d == -kd))

lemma pairKeysCheck_ok : pairKeysCheck = true := by decide +kernel

lemma core_s0_s1_check :
    (Vec.get L_VEC 0 == 0 && Vec.get D_VEC 0 == 0 &&
     Vec.get L_VEC 1 == 57 && Vec.get D_VEC 1 == 1) = true := by decide +kernel

private lemma edge0_aux {x0 xU xV : ℝ} (hx : ValidBias (bias3 x0 xU xV)) :
    edgeQ (bias3 x0 xU xV) 0 = (1 / 256 : ℝ) * (([-xU, -xU, -xU, -xU, xV, xV, xV, xV].map (fun t => 1 + t)).prod) ∧
    edgeEstar (bias3 x0 xU xV) 0 = 16 - ([-xU, -xU, -xU, -xU, xV, xV, xV, xV].map edgeTermR).sum := by
  have he : (Finset.univ : Finset (Fin 9)).erase 0 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [edgeQ, edgeEstar_eq_16_sub hx 0, he]
  constructor
  · simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign]; ring
  · simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign]; ring

lemma edge0_exact {x0 xU xV : ℝ} (hx : ValidBias (bias3 x0 xU xV)) :
    edgeQ (bias3 x0 xU xV) 0 = (1 / 256 : ℝ) * (([-xU, -xU, -xU, -xU, xV, xV, xV, xV].map (fun t => 1 + t)).prod) ∧
    edgeEstar (bias3 x0 xU xV) 0 = 16 - ([-xU, -xU, -xU, -xU, xV, xV, xV, xV].map edgeTermR).sum := edge0_aux hx

lemma edge1_exact {x0 xU xV : ℝ} (hx : ValidBias (bias3 x0 xU xV)) :
    edgeQ (bias3 x0 xU xV) 1 = (1 / 256 : ℝ) * (([-x0, -xU, xU, xU, -xV, xV, -xV, xV].map (fun t => 1 + t)).prod) ∧
    edgeEstar (bias3 x0 xU xV) 1 = 16 - ([-x0, -xU, xU, xU, -xV, xV, -xV, xV].map edgeTermR).sum := by
  have he : (Finset.univ : Finset (Fin 9)).erase 1 = {0, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [edgeQ, edgeEstar_eq_16_sub hx 1, he]
  constructor
  · simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign]; ring
  · simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign]; ring

lemma edge4_exact {x0 xU xV : ℝ} (hx : ValidBias (bias3 x0 xU xV)) :
    edgeQ (bias3 x0 xU xV) 4 = (1 / 256 : ℝ) * (([x0, -xU, xU, -xU, -xV, xU, -xV, xV].map (fun t => 1 + t)).prod) ∧
    edgeEstar (bias3 x0 xU xV) 4 = 16 - ([x0, -xU, xU, -xU, -xV, xU, -xV, xV].map edgeTermR).sum := by
  have he : (Finset.univ : Finset (Fin 9)).erase 4 = {0, 1, 2, 3, 5, 6, 7, 8} := by decide
  rw [edgeQ, edgeEstar_eq_16_sub hx 4, he]
  constructor
  · simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign]
  · simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign]

lemma edge_U_eq {x0 xU xV : ℝ} {i : Fin 9} (hi0 : i ≠ 0) (hiV : isV i = false) :
    edgeQ (bias3 x0 xU xV) i = edgeQ (bias3 x0 xU xV) 1 ∧
    edgeEstar (bias3 x0 xU xV) i = edgeEstar (bias3 x0 xU xV) 1 := by
  have aux : ∀ (j : Fin 9), j ∈ ({1, 2, 3, 6} : Finset (Fin 9)) →
      edgeQ (bias3 x0 xU xV) j = (1 / 256 : ℝ) * (1 - x0) * (1 - xU) * (1 + xU) ^ 2 * (1 - xV) ^ 2 * (1 + xV) ^ 2 ∧
      edgeEstar (bias3 x0 xU xV) j = -(Real.log (edgeQ (bias3 x0 xU xV) j) / Real.log 2) +
        binEnt2 ((1 + x0) / 2) + 3 * binEnt2 ((1 + xU) / 2) + 4 * binEnt2 ((1 + xV) / 2) := by
    intro j hj
    fin_cases j <;> simp at hj <;> dsimp only
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨1, by decide⟩ = {0, 2, 3, 4, 5, 6, 7, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨2, by decide⟩ = {0, 1, 3, 4, 5, 6, 7, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨3, by decide⟩ = {0, 1, 2, 4, 5, 6, 7, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨6, by decide⟩ = {0, 1, 2, 3, 4, 5, 7, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
  have hi : i ∈ ({1, 2, 3, 6} : Finset (Fin 9)) := by fin_cases i <;> simp [isV] at hi0 hiV ⊢
  obtain ⟨q1, e1⟩ := aux i hi; obtain ⟨q2, e2⟩ := aux 1 (by decide)
  have hq : edgeQ (bias3 x0 xU xV) i = edgeQ (bias3 x0 xU xV) 1 := q1.trans q2.symm
  exact ⟨hq, by rw [e1, e2, hq]⟩

lemma edge_V_eq {x0 xU xV : ℝ} {i : Fin 9} (hiV : isV i = true) :
    edgeQ (bias3 x0 xU xV) i = edgeQ (bias3 x0 xU xV) 4 ∧
    edgeEstar (bias3 x0 xU xV) i = edgeEstar (bias3 x0 xU xV) 4 := by
  have aux : ∀ (j : Fin 9), j ∈ ({4, 5, 7, 8} : Finset (Fin 9)) →
      edgeQ (bias3 x0 xU xV) j = (1 / 256 : ℝ) * (1 + x0) * (1 - xU) ^ 2 * (1 + xU) ^ 2 * (1 - xV) ^ 2 * (1 + xV) ∧
      edgeEstar (bias3 x0 xU xV) j = -(Real.log (edgeQ (bias3 x0 xU xV) j) / Real.log 2) +
        binEnt2 ((1 + x0) / 2) + 4 * binEnt2 ((1 + xU) / 2) + 3 * binEnt2 ((1 + xV) / 2) := by
    intro j hj
    fin_cases j <;> simp at hj <;> dsimp only
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨4, by decide⟩ = {0, 1, 2, 3, 5, 6, 7, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨5, by decide⟩ = {0, 1, 2, 3, 4, 6, 7, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨7, by decide⟩ = {0, 1, 2, 3, 4, 5, 6, 8} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
    · have he : (Finset.univ : Finset (Fin 9)).erase ⟨8, by decide⟩ = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
      constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff, bias3, isV, edgeSign, edgeBit, boolSign] <;> ring
  have hi : i ∈ ({4, 5, 7, 8} : Finset (Fin 9)) := by fin_cases i <;> simp [isV] at hiV ⊢
  obtain ⟨q1, e1⟩ := aux i hi; obtain ⟨q2, e2⟩ := aux 4 (by decide)
  have hq : edgeQ (bias3 x0 xU xV) i = edgeQ (bias3 x0 xU xV) 4 := q1.trans q2.symm
  exact ⟨hq, by rw [e1, e2, hq]⟩

lemma edge_const_eq {x : ℝ} (i : Fin 9) :
    edgeQ (fun _ => x) i = edgeQ (fun _ => x) 0 ∧
    edgeEstar (fun _ => x) i = edgeEstar (fun _ => x) 0 := by
  have hb : (fun _ : Fin 9 => x) = bias3 x x x := by funext j; simp [bias3]
  rw [hb]
  have aux0 : edgeQ (bias3 x x x) 0 = (1 / 256 : ℝ) * (1 - x) ^ 4 * (1 + x) ^ 4 ∧
      edgeEstar (bias3 x x x) 0 = -(Real.log (edgeQ (bias3 x x x) 0) / Real.log 2) + 8 * binEnt2 ((1 + x) / 2) := by
    have he : (Finset.univ : Finset (Fin 9)).erase 0 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
    constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [bias3, edgeSign, edgeBit, boolSign]; ring
  by_cases h0 : i = 0
  · subst h0; exact ⟨rfl, rfl⟩
  · by_cases hV : isV i = true
    · obtain ⟨q, e⟩ := edge_V_eq (x0 := x) (xU := x) (xV := x) hV
      rw [q, e]
      have h4 : edgeQ (bias3 x x x) 4 = (1 / 256 : ℝ) * (1 - x) ^ 4 * (1 + x) ^ 4 ∧
          edgeEstar (bias3 x x x) 4 = -(Real.log (edgeQ (bias3 x x x) 4) / Real.log 2) + 8 * binEnt2 ((1 + x) / 2) := by
        have he : (Finset.univ : Finset (Fin 9)).erase 4 = {0, 1, 2, 3, 5, 6, 7, 8} := by decide
        constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [bias3, edgeSign, edgeBit, boolSign]; ring
      exact ⟨h4.1.trans aux0.1.symm, by rw [h4.2, aux0.2, h4.1.trans aux0.1.symm]⟩
    · have hVf : isV i = false := Bool.eq_false_iff.mpr hV
      obtain ⟨q, e⟩ := edge_U_eq (x0 := x) (xU := x) (xV := x) h0 hVf
      rw [q, e]
      have h1 : edgeQ (bias3 x x x) 1 = (1 / 256 : ℝ) * (1 - x) ^ 4 * (1 + x) ^ 4 ∧
          edgeEstar (bias3 x x x) 1 = -(Real.log (edgeQ (bias3 x x x) 1) / Real.log 2) + 8 * binEnt2 ((1 + x) / 2) := by
        have he : (Finset.univ : Finset (Fin 9)).erase 1 = {0, 2, 3, 4, 5, 6, 7, 8} := by decide
        constructor <;> [unfold edgeQ; unfold edgeEstar] <;> rw [he] <;> simp [bias3, edgeSign, edgeBit, boolSign]; ring
      exact ⟨h1.1.trans aux0.1.symm, by rw [h1.2, aux0.2, h1.1.trans aux0.1.symm]⟩


def V1 (α : Type) : Type := α × α
def V2 (α : Type) : Type := V1 α × V1 α
def V3 (α : Type) : Type := V2 α × V2 α
def V4 (α : Type) : Type := V3 α × V3 α
def V5 (α : Type) : Type := V4 α × V4 α
def V6 (α : Type) : Type := V5 α × V5 α
def V7 (α : Type) : Type := V6 α × V6 α
def V8 (α : Type) : Type := V7 α × V7 α
def V9 (α : Type) : Type := V8 α × V8 α

def vPairOf {α β : Type} (mk : List α → β × List α) (xs : List α) : (β × β) × List α :=
  let a := mk xs; let b := mk a.2; ((a.1, b.1), b.2)
def v0Of {α : Type} (d : α) : List α → α × List α | [] => (d, []) | x :: xs => (x, xs)
def v1Of {α : Type} (d : α) (xs : List α) : V1 α × List α := vPairOf (v0Of d) xs
def v2Of {α : Type} (d : α) (xs : List α) : V2 α × List α := vPairOf (v1Of d) xs
def v3Of {α : Type} (d : α) (xs : List α) : V3 α × List α := vPairOf (v2Of d) xs
def v4Of {α : Type} (d : α) (xs : List α) : V4 α × List α := vPairOf (v3Of d) xs
def v5Of {α : Type} (d : α) (xs : List α) : V5 α × List α := vPairOf (v4Of d) xs
def v6Of {α : Type} (d : α) (xs : List α) : V6 α × List α := vPairOf (v5Of d) xs
def v7Of {α : Type} (d : α) (xs : List α) : V7 α × List α := vPairOf (v6Of d) xs
def v8Of {α : Type} (d : α) (xs : List α) : V8 α × List α := vPairOf (v7Of d) xs
def v9Of {α : Type} (d : α) (xs : List α) : V9 α × List α := vPairOf (v8Of d) xs
def v9OfList {α : Type} (d : α) (xs : List α) : V9 α := (v9Of d xs).1

def v9Rep {α : Type} (x : α) : V9 α :=
  let v1 : V1 α := (x, x); let v2 : V2 α := (v1, v1); let v3 : V3 α := (v2, v2)
  let v4 : V4 α := (v3, v3); let v5 : V5 α := (v4, v4); let v6 : V6 α := (v5, v5)
  let v7 : V7 α := (v6, v6); let v8 : V8 α := (v7, v7); (v8, v8)

def v1Get {α : Type} (v : V1 α) (i : Nat) : α := if i < 1 then v.1 else v.2
def v2Get {α : Type} (v : V2 α) (i : Nat) : α := if i < 2 then v1Get v.1 i else v1Get v.2 (i - 2)
def v3Get {α : Type} (v : V3 α) (i : Nat) : α := if i < 4 then v2Get v.1 i else v2Get v.2 (i - 4)
def v4Get {α : Type} (v : V4 α) (i : Nat) : α := if i < 8 then v3Get v.1 i else v3Get v.2 (i - 8)
def v5Get {α : Type} (v : V5 α) (i : Nat) : α := if i < 16 then v4Get v.1 i else v4Get v.2 (i - 16)
def v6Get {α : Type} (v : V6 α) (i : Nat) : α := if i < 32 then v5Get v.1 i else v5Get v.2 (i - 32)
def v7Get {α : Type} (v : V7 α) (i : Nat) : α := if i < 64 then v6Get v.1 i else v6Get v.2 (i - 64)
def v8Get {α : Type} (v : V8 α) (i : Nat) : α := if i < 128 then v7Get v.1 i else v7Get v.2 (i - 128)
def v9Get {α : Type} (v : V9 α) (i : Nat) : α := if i < 256 then v8Get v.1 i else v8Get v.2 (i - 256)

def v1Upd {α : Type} (f : α → α) (v : V1 α) (i : Nat) : V1 α := if i < 1 then (f v.1, v.2) else (v.1, f v.2)
def v2Upd {α : Type} (f : α → α) (v : V2 α) (i : Nat) : V2 α := if i < 2 then (v1Upd f v.1 i, v.2) else (v.1, v1Upd f v.2 (i - 2))
def v3Upd {α : Type} (f : α → α) (v : V3 α) (i : Nat) : V3 α := if i < 4 then (v2Upd f v.1 i, v.2) else (v.1, v2Upd f v.2 (i - 4))
def v4Upd {α : Type} (f : α → α) (v : V4 α) (i : Nat) : V4 α := if i < 8 then (v3Upd f v.1 i, v.2) else (v.1, v3Upd f v.2 (i - 8))
def v5Upd {α : Type} (f : α → α) (v : V5 α) (i : Nat) : V5 α := if i < 16 then (v4Upd f v.1 i, v.2) else (v.1, v4Upd f v.2 (i - 16))
def v6Upd {α : Type} (f : α → α) (v : V6 α) (i : Nat) : V6 α := if i < 32 then (v5Upd f v.1 i, v.2) else (v.1, v5Upd f v.2 (i - 32))
def v7Upd {α : Type} (f : α → α) (v : V7 α) (i : Nat) : V7 α := if i < 64 then (v6Upd f v.1 i, v.2) else (v.1, v6Upd f v.2 (i - 64))
def v8Upd {α : Type} (f : α → α) (v : V8 α) (i : Nat) : V8 α := if i < 128 then (v7Upd f v.1 i, v.2) else (v.1, v7Upd f v.2 (i - 128))
def v9Upd {α : Type} (f : α → α) (v : V9 α) (i : Nat) : V9 α := if i < 256 then (v8Upd f v.1 i, v.2) else (v.1, v8Upd f v.2 (i - 256))

private lemma vPair_of_spec {α β γ : Type} (d : α) (n m : Nat) (hnm : n + n = m)
    (mk : List α → β × List α) (get : β → Nat → α)
    (mk2 : List α → γ × List α) (get2 : γ → Nat → α)
    (pr : γ → β × β)
    (hmk : ∀ xs, (mk2 xs).2 = (vPairOf mk xs).2 ∧ pr (mk2 xs).1 = (vPairOf mk xs).1)
    (hget : ∀ v i, get2 v i = if i < n then get (pr v).1 i else get (pr v).2 (i - n))
    (h : ∀ xs : List α, (mk xs).2 = xs.drop n ∧ ∀ i < n, get (mk xs).1 i = xs.getD i d)
    (xs : List α) :
    (mk2 xs).2 = xs.drop m ∧ ∀ i < m, get2 (mk2 xs).1 i = xs.getD i d := by
  subst hnm
  obtain ⟨ha2, hag⟩ := h xs; obtain ⟨hb2, hbg⟩ := h (mk xs).2
  obtain ⟨hm2, hmp⟩ := hmk xs
  unfold vPairOf at hm2 hmp; dsimp only at hm2 hmp
  refine ⟨by rw [hm2, hb2, ha2, List.drop_drop], fun i hi => ?_⟩
  rw [hget, hmp]; dsimp only
  split_ifs with hlt
  · exact hag i hlt
  · rw [hbg (i - n) (by omega), ha2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, show n + (i - n) = i by omega]

lemma v9Get_ofList_getD {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < 512) :
    v9Get (v9OfList d xs) i = xs.getD i d := by
  have s0 : ∀ l : List α, (v0Of d l).2 = l.drop 1 ∧ ∀ k < 1, (v0Of d l).1 = l.getD k d := fun l => by
    cases l <;> refine ⟨rfl, fun k hk => by have h0 : k = 0 := by omega
                                            subst h0; rfl⟩
  have s1 := vPair_of_spec d 1 2 rfl (v0Of d) (fun x _ => x) (v1Of d) v1Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s0
  have s2 := vPair_of_spec d 2 4 rfl (v1Of d) v1Get (v2Of d) v2Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s1
  have s3 := vPair_of_spec d 4 8 rfl (v2Of d) v2Get (v3Of d) v3Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s2
  have s4 := vPair_of_spec d 8 16 rfl (v3Of d) v3Get (v4Of d) v4Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s3
  have s5 := vPair_of_spec d 16 32 rfl (v4Of d) v4Get (v5Of d) v5Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s4
  have s6 := vPair_of_spec d 32 64 rfl (v5Of d) v5Get (v6Of d) v6Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s5
  have s7 := vPair_of_spec d 64 128 rfl (v6Of d) v6Get (v7Of d) v7Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s6
  have s8 := vPair_of_spec d 128 256 rfl (v7Of d) v7Get (v8Of d) v8Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s7
  exact (vPair_of_spec d 256 512 rfl (v8Of d) v8Get (v9Of d) v9Get (fun x => x) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) s8 xs).2 i hi

lemma v9Get_ofList {α : Type} (d : α) (xs : List α) {i : Nat} (hi : i < 512) :
    v9Get (v9OfList d xs) i = Vec.get (Vec.ofList d 9 xs) i := by
  rw [v9Get_ofList_getD d xs hi, vecOfList_get d 9 xs (by omega)]

private lemma vPair_upd_spec {α β : Type} (n : Nat) (get : β → Nat → α) (upd : (α → α) → β → Nat → β)
    (h : ∀ (f : α → α) (v : β) (i j : Nat), i < n → j < n → get (upd f v i) j = if j = i then f (get v j) else get v j)
    (f : α → α) (v : β × β) (i j : Nat) (hi : i < n + n) (hj : j < n + n) :
    (let v' := if i < n then (upd f v.1 i, v.2) else (v.1, upd f v.2 (i - n))
     if j < n then get v'.1 j else get v'.2 (j - n)) =
    if j = i then f (if j < n then get v.1 j else get v.2 (j - n))
    else (if j < n then get v.1 j else get v.2 (j - n)) := by
  by_cases hil : i < n <;> by_cases hjl : j < n <;> simp only [hil, hjl, ↓reduceIte]
  · exact h f v.1 i j hil hjl
  · simp [show j ≠ i by omega]
  · simp [show j ≠ i by omega]
  · rw [h f v.2 (i - n) (j - n) (by omega) (by omega)]
    by_cases he : j = i <;> simp [he, show j - n = i - n ↔ j = i by omega]

lemma v9Get_upd {α : Type} (f : α → α) (v : V9 α) {i j : Nat} (hi : i < 512) (hj : j < 512) :
    v9Get (v9Upd f v i) j = if j = i then f (v9Get v j) else v9Get v j := by
  have u0 : ∀ (g : α → α) (x : α) (a b : Nat), a < 1 → b < 1 → g x = if b = a then g x else x := fun _ _ a b ha hb => by
    have h0 : b = a := by omega
    simp [h0]
  have u1 : ∀ g (w : V1 α) a b, a < 2 → b < 2 → v1Get (v1Upd g w a) b = if b = a then g (v1Get w b) else v1Get w b :=
    vPair_upd_spec 1 (fun x _ => x) (fun g x _ => g x) u0
  have u2 : ∀ g (w : V2 α) a b, a < 4 → b < 4 → v2Get (v2Upd g w a) b = if b = a then g (v2Get w b) else v2Get w b :=
    vPair_upd_spec 2 v1Get v1Upd u1
  have u3 : ∀ g (w : V3 α) a b, a < 8 → b < 8 → v3Get (v3Upd g w a) b = if b = a then g (v3Get w b) else v3Get w b :=
    vPair_upd_spec 4 v2Get v2Upd u2
  have u4 : ∀ g (w : V4 α) a b, a < 16 → b < 16 → v4Get (v4Upd g w a) b = if b = a then g (v4Get w b) else v4Get w b :=
    vPair_upd_spec 8 v3Get v3Upd u3
  have u5 : ∀ g (w : V5 α) a b, a < 32 → b < 32 → v5Get (v5Upd g w a) b = if b = a then g (v5Get w b) else v5Get w b :=
    vPair_upd_spec 16 v4Get v4Upd u4
  have u6 : ∀ g (w : V6 α) a b, a < 64 → b < 64 → v6Get (v6Upd g w a) b = if b = a then g (v6Get w b) else v6Get w b :=
    vPair_upd_spec 32 v5Get v5Upd u5
  have u7 : ∀ g (w : V7 α) a b, a < 128 → b < 128 → v7Get (v7Upd g w a) b = if b = a then g (v7Get w b) else v7Get w b :=
    vPair_upd_spec 64 v6Get v6Upd u6
  have u8 : ∀ g (w : V8 α) a b, a < 256 → b < 256 → v8Get (v8Upd g w a) b = if b = a then g (v8Get w b) else v8Get w b :=
    vPair_upd_spec 128 v7Get v7Upd u7
  exact vPair_upd_spec 256 v8Get v8Upd u8 f v i j hi hj

lemma v9Get_rep {α : Type} (x : α) (i : Nat) : v9Get (v9Rep x) i = x := by
  have r1 : ∀ j, v1Get (x, x) j = x := fun j => by unfold v1Get; split_ifs <;> rfl
  have r2 : ∀ j, v2Get ((x, x), (x, x)) j = x := fun j => by unfold v2Get; split_ifs <;> exact r1 _
  let c2 : V2 α := ((x, x), (x, x))
  have r3 : ∀ j, v3Get (c2, c2) j = x := fun j => by unfold v3Get; split_ifs <;> exact r2 _
  have r4 : ∀ j, v4Get ((c2, c2), (c2, c2)) j = x := fun j => by unfold v4Get; split_ifs <;> exact r3 _
  let c4 : V4 α := ((c2, c2), (c2, c2))
  have r5 : ∀ j, v5Get (c4, c4) j = x := fun j => by unfold v5Get; split_ifs <;> exact r4 _
  have r6 : ∀ j, v6Get ((c4, c4), (c4, c4)) j = x := fun j => by unfold v6Get; split_ifs <;> exact r5 _
  let c6 : V6 α := ((c4, c4), (c4, c4))
  have r7 : ∀ j, v7Get (c6, c6) j = x := fun j => by unfold v7Get; split_ifs <;> exact r6 _
  have r8 : ∀ j, v8Get ((c6, c6), (c6, c6)) j = x := fun j => by unfold v8Get; split_ifs <;> exact r7 _
  unfold v9Rep v9Get; dsimp only; split_ifs <;> exact r8 _

def L_V9 : V9 Int := v9OfList 0 L_LIST
def E_V9 : V9 Int := v9OfList 0 E_LIST
def D_V9 : V9 Int := v9OfList 0 D_LIST
def EC_V9 : V9 Int := v9OfList 0 EC_LIST
def DC_V9 : V9 Int := v9OfList 0 DC_LIST

def pop9 (s : Nat) : Nat :=
  s % 2 + (s / 2) % 2 + (s / 4) % 2 + (s / 8) % 2 + (s / 16) % 2 +
  (s / 32) % 2 + (s / 64) % 2 + (s / 128) % 2 + (s / 256) % 2
def popU (s : Nat) : Nat := (s / 2) % 2 + (s / 4) % 2 + (s / 8) % 2 + (s / 64) % 2
def popV (s : Nat) : Nat := (s / 16) % 2 + (s / 32) % 2 + (s / 128) % 2 + (s / 256) % 2

private lemma pop_fast_check :
    (List.range 512).all (fun s => pop9 s == popcnt9 s && popU s == popcntU s && popV s == popcntV s) = true := by
  decide +kernel

lemma pop9_eq {s : Nat} (hs : s < 512) : popcnt9 s = pop9 s := by
  have h := List.all_eq_true.mp pop_fast_check s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.symm

lemma popU_eq {s : Nat} (hs : s < 512) : popcntU s = popU s := by
  have h := List.all_eq_true.mp pop_fast_check s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2.symm

lemma popV_eq {s : Nat} (hs : s < 512) : popcntV s = popV s := by
  have h := List.all_eq_true.mp pop_fast_check s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.2.symm

def perm9 (p0 p1 p2 p3 p4 p5 p6 p7 p8 s : Nat) : Nat :=
  (if s % 2 == 1 then p0 else 0) +
  (if (s / 2) % 2 == 1 then p1 else 0) +
  (if (s / 4) % 2 == 1 then p2 else 0) +
  (if (s / 8) % 2 == 1 then p3 else 0) +
  (if (s / 16) % 2 == 1 then p4 else 0) +
  (if (s / 32) % 2 == 1 then p5 else 0) +
  (if (s / 64) % 2 == 1 then p6 else 0) +
  (if (s / 128) % 2 == 1 then p7 else 0) +
  (if (s / 256) % 2 == 1 then p8 else 0)

lemma permMask_eq_perm9 (f : Fin 9 → Fin 9) (s : Nat) :
    permMask f s = perm9 (2 ^ (f 0).val) (2 ^ (f 1).val) (2 ^ (f 2).val) (2 ^ (f 3).val)
      (2 ^ (f 4).val) (2 ^ (f 5).val) (2 ^ (f 6).val) (2 ^ (f 7).val) (2 ^ (f 8).val) s := by
  have hfr : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide
  have step : ∀ (c : Bool) (a b : Nat), (if c then a + b else a) = a + (if c then b else 0) :=
    fun c a b => by cases c <;> simp
  unfold permMask perm9 hasBit; rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.pow_zero, Nat.pow_one, Nat.div_one, Nat.reducePow, Nat.zero_add, step]; rfl

lemma add_pow2_bit (m p q : Nat) (hp0 : (m / 2 ^ p) % 2 = 0) :
    ((m + 2 ^ p) / 2 ^ q) % 2 = if q = p then 1 else (m / 2 ^ q) % 2 := by
  by_cases he : q = p
  · rw [he, Nat.add_div_right _ (Nat.two_pow_pos p)]; simp; omega
  · simp only [he, ↓reduceIte]
    rcases lt_or_gt_of_ne he with hlt | hgt
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hr, show q + r + 1 = q + (r + 1) by omega, Nat.pow_add,
        Nat.mul_comm (2 ^ q), Nat.add_mul_div_right _ _ (Nat.two_pow_pos q),
        Nat.pow_succ, Nat.mul_comm _ 2, Nat.add_mul_mod_self_left]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hgt
      have h2q : 2 ^ q = 2 ^ p * (2 * 2 ^ r) := by
        rw [hr, ← Nat.pow_succ', ← Nat.pow_add, show p + (r + 1) = p + r + 1 by omega]
      rw [h2q, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (Nat.two_pow_pos p),
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        show (m / 2 ^ p + 1) / 2 = (m / 2 ^ p) / 2 by omega]

lemma add_pow2_lt512 {m b : Nat} (hb : b < 9) (hm : m < 512) (hb0 : (m / 2 ^ b) % 2 = 0) :
    m + 2 ^ b < 512 := by
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have h512 : 512 = 2 ^ b * (2 * 2 ^ (8 - b)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show b + (8 - b + 1) = 9 by omega]
  have hq : m / 2 ^ b < 2 * 2 ^ (8 - b) := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; exact h512 ▸ hm
  have hdm := Nat.div_add_mod m (2 ^ b); have hmr := Nat.mod_lt m hpos
  have : (m / 2 ^ b + 1) + 1 ≤ 2 * 2 ^ (8 - b) := by omega
  rw [h512]; nlinarith

end C71a

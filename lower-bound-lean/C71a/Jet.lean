module

public import C71a.Interval
public import C71a.AG23Core

@[expose] public section

namespace C71a


abbrev J := I × I × I

noncomputable def C_REAL : ℝ := (6521851167688 : ℝ) / (1000000000000 : ℝ)
noncomputable def B_LO_R : ℝ := (899 : ℝ) / (2000000 : ℝ)
noncomputable def B_MID_R : ℝ := (451 : ℝ) / (1000000 : ℝ)
noncomputable def B_HI_R : ℝ := (903 : ℝ) / (2000000 : ℝ)
noncomputable def PEN_R : ℝ := (1 : ℝ) / (30 : ℝ)
noncomputable def A_LYAP_R : ℝ := (531 : ℝ) / (100 : ℝ)
noncomputable def DELTA_R : ℝ := (23975 : ℝ) / (10000000 : ℝ)

def B_LO_I : I := iRat 899 2000000
def B_MID_I : I := iRat 451 1000000
def B_HI_I : I := iRat 903 2000000
def B_INT : I := (B_LO_I.1, B_HI_I.2)
def B0_INT : I := (0, B_HI_I.2)
def Q_INT : I := iRat 1 256
def C_INT : I := iRat 6521851167688 1000000000000
def PEN_INT : I := iRat 1 30
def A_LYAP_I : I := iRat 531 100
def HALF_INT : I := iRat 1 2
def XMAX_INT : I := iRat 1 1000
def HALF_SCALE : Int := SCALE / 2

lemma iMem_C : IMem C_INT C_REAL := by simpa [C_INT, C_REAL] using iMem_rat 6521851167688 (by decide : (0 : Int) < 1000000000000)
lemma iMem_Q : IMem Q_INT ((1 : ℝ) / 256) := by simpa [Q_INT] using iMem_rat 1 (by decide : (0 : Int) < 256)
lemma iMem_PEN : IMem PEN_INT PEN_R := by simpa [PEN_INT, PEN_R] using iMem_rat 1 (by decide : (0 : Int) < 30)
lemma iMem_A_LYAP : IMem A_LYAP_I A_LYAP_R := by simpa [A_LYAP_I, A_LYAP_R] using iMem_rat 531 (by decide : (0 : Int) < 100)
lemma iMem_HALF : IMem HALF_INT ((1 : ℝ) / 2) := by simpa [HALF_INT] using iMem_rat 1 (by decide : (0 : Int) < 2)
lemma iMem_B_LO : IMem B_LO_I B_LO_R := by simpa [B_LO_I, B_LO_R] using iMem_rat 899 (by decide : (0 : Int) < 2000000)
lemma iMem_B_MID : IMem B_MID_I B_MID_R := by simpa [B_MID_I, B_MID_R] using iMem_rat 451 (by decide : (0 : Int) < 1000000)
lemma iMem_B_HI : IMem B_HI_I B_HI_R := by simpa [B_HI_I, B_HI_R] using iMem_rat 903 (by decide : (0 : Int) < 2000000)
lemma iMem_XMAX : IMem XMAX_INT ((1 : ℝ) / 1000) := by simpa [XMAX_INT] using iMem_rat 1 (by decide : (0 : Int) < 1000)

lemma iMem_B_of_Icc {b : ℝ} (h1 : B_LO_R ≤ b) (h2 : b ≤ B_HI_R) : IMem B_INT b :=
  ⟨iMem_B_LO.1.trans h1, h2.trans iMem_B_HI.2⟩

lemma iMem_B0_zero : IMem B0_INT 0 := by
  refine ⟨by simp [B0_INT], ?_⟩
  have : (0 : Int) ≤ B_HI_I.2 := by decide
  exact div_nonneg (by exact_mod_cast this) scale_r_pos.le

lemma iMem_B0_of_B {b : ℝ} (hb : IMem B_INT b) : IMem B0_INT b := by
  have h0 : (0 : Int) ≤ B_LO_I.1 := by decide
  exact ⟨by simp only [B0_INT, Int.cast_zero, zero_div]; exact (div_nonneg (by exact_mod_cast h0) scale_r_pos.le).trans hb.1, hb.2⟩

def fastLog2Step (k : Nat) (st : Nat × Nat) : Nat × Nat :=
  let p := 1 <<< k
  if p ≤ st.1 then (st.1 / p, st.2 + k) else st

def fastLog2 (n : Nat) : Nat :=
  let s0 := fastLog2Step 64 (n, 0)
  let s1 := fastLog2Step 32 s0
  let s2 := fastLog2Step 16 s1
  let s3 := fastLog2Step 8 s2
  let s4 := fastLog2Step 4 s3
  let s5 := fastLog2Step 2 s4
  let s6 := fastLog2Step 1 s5
  s6.2

private lemma fastLog2Step_inv (k w : Nat) {n acc : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ (k + w)) :
    let r := fastLog2Step k (n, acc)
    1 ≤ r.1 ∧ r.1 < 2 ^ (max k w) ∧ r.1 * 2 ^ r.2 ≤ n * 2 ^ acc ∧ (n + 1) * 2 ^ acc ≤ (r.1 + 1) * 2 ^ r.2 := by
  dsimp only [fastLog2Step]
  have hp : (1 : Nat) <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [hp]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  split
  · rename_i hge
    dsimp only
    have hd1 : 1 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hd2 : n / 2 ^ k < 2 ^ max k w := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← Nat.pow_add]
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have hdm := Nat.div_add_mod n (2 ^ k)
    have hmd := Nat.mod_lt n hpos
    refine ⟨hd1, hd2, ?_, ?_⟩
    · rw [Nat.pow_add, Nat.mul_comm (2 ^ acc), ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; omega)
    · rw [Nat.pow_add, Nat.mul_comm (2 ^ acc), ← Nat.mul_assoc]
      have hup : n < (n / 2 ^ k + 1) * 2 ^ k := by
        have : (n / 2 ^ k + 1) * 2 ^ k = 2 ^ k * (n / 2 ^ k) + 2 ^ k := by ring
        omega
      exact Nat.mul_le_mul_right (2 ^ acc) hup
  · rename_i hlt_p
    dsimp only
    refine ⟨hn, lt_of_lt_of_le (Nat.lt_of_not_le hlt_p) (Nat.pow_le_pow_right (by omega) (by omega)),
      le_rfl, le_rfl⟩

lemma fastLog2_spec {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 128) :
    2 ^ fastLog2 n ≤ n ∧ n < 2 ^ (fastLog2 n + 1) := by
  have h0 := fastLog2Step_inv 64 64 (n := n) (acc := 0) hn hlt
  rcases e0 : fastLog2Step 64 (n, 0) with ⟨n0, a0⟩; rw [e0] at h0
  have h1 := fastLog2Step_inv 32 32 (n := n0) (acc := a0) h0.1 h0.2.1
  rcases e1 : fastLog2Step 32 (n0, a0) with ⟨n1, a1⟩; rw [e1] at h1
  have h2 := fastLog2Step_inv 16 16 (n := n1) (acc := a1) h1.1 h1.2.1
  rcases e2 : fastLog2Step 16 (n1, a1) with ⟨n2, a2⟩; rw [e2] at h2
  have h3 := fastLog2Step_inv 8 8 (n := n2) (acc := a2) h2.1 h2.2.1
  rcases e3 : fastLog2Step 8 (n2, a2) with ⟨n3, a3⟩; rw [e3] at h3
  have h4 := fastLog2Step_inv 4 4 (n := n3) (acc := a3) h3.1 h3.2.1
  rcases e4 : fastLog2Step 4 (n3, a3) with ⟨n4, a4⟩; rw [e4] at h4
  have h5 := fastLog2Step_inv 2 2 (n := n4) (acc := a4) h4.1 h4.2.1
  rcases e5 : fastLog2Step 2 (n4, a4) with ⟨n5, a5⟩; rw [e5] at h5
  have h6 := fastLog2Step_inv 1 1 (n := n5) (acc := a5) h5.1 h5.2.1
  rcases e6 : fastLog2Step 1 (n5, a5) with ⟨n6, a6⟩; rw [e6] at h6
  have heq1 : n6 = 1 := by
    have h6a := h6.1; have h6b := h6.2.1; simp only [max_self, Nat.pow_one] at h6b; omega
  have hlo : 2 ^ a6 ≤ n := by
    have := le_trans h6.2.2.1 (le_trans h5.2.2.1 (le_trans h4.2.2.1 (le_trans h3.2.2.1 (le_trans h2.2.2.1 (le_trans h1.2.2.1 h0.2.2.1)))))
    simp only [heq1, Nat.one_mul, Nat.pow_zero, Nat.mul_one] at this; exact this
  have hhi : n < 2 ^ (a6 + 1) := by
    have := le_trans h0.2.2.2 (le_trans h1.2.2.2 (le_trans h2.2.2.2 (le_trans h3.2.2.2 (le_trans h4.2.2.2 (le_trans h5.2.2.2 h6.2.2.2)))))
    simp only [heq1, Nat.pow_zero, Nat.mul_one] at this; rw [Nat.pow_succ, Nat.mul_comm]; omega
  have hfl : fastLog2 n = a6 := by unfold fastLog2; dsimp only; rw [e0, e1, e2, e3, e4, e5, e6]
  rw [hfl]; exact ⟨hlo, hhi⟩

def logAtPos (ln2 : I) (n : Int) (terms : Nat) (tail : Int) : I × Bool :=
  if 0 < n ∧ n < ((2 : Int) ^ 128) then
    let t := fastLog2 n.toNat
    let p : Int := (2 : Int) ^ t
    (iAdd (iDiv (lnUnit n p terms tail) ln2) (iExact ((t : Int) - 96)), decide (0 < ln2.1))
  else (iZero, false)

lemma logAtPos_sound {ln2 : I} {n : Int} {terms : Nat} {tail : Int}
    (hln2 : IMem ln2 (Real.log 2))
    (htail : 9 * SCALE ≤ 4 * ((2 * terms + 1 : Nat) : Int) * (3 : Int) ^ (2 * terms + 1) * tail)
    (hok : (logAtPos ln2 n terms tail).2 = true) :
    0 < (n : ℝ) / SCALE_R ∧
    IMem (logAtPos ln2 n terms tail).1 (Real.log ((n : ℝ) / SCALE_R) / Real.log 2) := by
  unfold logAtPos at hok ⊢
  split at hok
  · rename_i hrng
    simp only [hrng, and_self, ↓reduceIte, decide_eq_true_eq] at hok ⊢
    have hn1 : 1 ≤ n.toNat := by omega
    have hnt : (n.toNat : Int) = n := Int.toNat_of_nonneg (by omega)
    have hnlt : n.toNat < 2 ^ 128 := by omega
    have hfl := fastLog2_spec hn1 hnlt
    set t := fastLog2 n.toNat
    have hp : (0 : Int) < (2 : Int) ^ t := by positivity
    have hba : (2 : Int) ^ t ≤ n := by rw [← hnt]; exact_mod_cast hfl.1
    have hab : n ≤ 2 * (2 : Int) ^ t := by
      have hlt' : n < (2 : Int) ^ (t + 1) := by rw [← hnt]; exact_mod_cast hfl.2
      rw [pow_succ, mul_comm] at hlt'; omega
    have hlu := iMem_lnUnit hp hba hab htail
    have hdiv := iMem_div hlu hln2 hok
    have hadd := iMem_add hdiv (iMem_exact ((t : Int) - 96))
    have hnp : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hrng.1
    refine ⟨div_pos hnp scale_r_pos, ?_⟩
    convert hadd using 1
    have hl2 := log2_ne
    have hpp : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [show (((2 : Int) ^ t : Int) : ℝ) = (2 : ℝ) ^ t by push_cast; rfl,
        Real.log_div hnp.ne' scale_r_ne, Real.log_div hnp.ne' hpp.ne',
        SCALE_R, Real.log_pow, Real.log_pow]
    push_cast; field_simp; ring
  · simp at hok

def logAtI (ln2 : I) (x : I) (terms : Nat) (tail : Int) : I × Bool :=
  let a := logAtPos ln2 x.1 terms tail
  let b := logAtPos ln2 x.2 terms tail
  ((a.1.1, b.1.2), a.2 && b.2)

lemma logAtI_sound {ln2 x : I} {r : ℝ} {terms : Nat} {tail : Int}
    (hln2 : IMem ln2 (Real.log 2))
    (htail : 9 * SCALE ≤ 4 * ((2 * terms + 1 : Nat) : Int) * (3 : Int) ^ (2 * terms + 1) * tail)
    (hx : IMem x r) (hok : (logAtI ln2 x terms tail).2 = true) :
    0 < r ∧ IMem (logAtI ln2 x terms tail).1 (Real.log r / Real.log 2) := by
  simp only [logAtI, Bool.and_eq_true] at hok ⊢
  obtain ⟨hp1, hm1⟩ := logAtPos_sound hln2 htail hok.1
  obtain ⟨_, hm2⟩ := logAtPos_sound hln2 htail hok.2
  have hrp : 0 < r := lt_of_lt_of_le hp1 hx.1
  refine ⟨hrp, ?_, ?_⟩
  · exact hm1.1.trans (div_le_div_of_nonneg_right (Real.log_le_log hp1 hx.1) log2_pos.le)
  · exact (div_le_div_of_nonneg_right (Real.log_le_log hrp hx.2) log2_pos.le).trans hm2.2

def lgNear1 (iv c0 lgc0 x : I) : I × Bool :=
  let den := iAdd x c0
  if 0 < x.1 ∧ 0 < den.1 then
    let s := iDiv (iSub' x c0) den
    let sa := iAbs s
    if sa.2 < HALF_SCALE then
      let s3 := iMul (iSq s) sa
      let rem := cdiv (8 * s3.2) 9
      let t2 := iMulI s 2
      let lnR := (t2.1 - rem, t2.2 + rem)
      (iAdd lgc0 (iMul lnR iv), true)
    else (iZero, false)
  else (iZero, false)

lemma lgNear1_sound {iv c0 lgc0 x : I} {c_r r : ℝ}
    (hiv : IMem iv (Real.log 2)⁻¹)
    (hc0_pos : 0 < c_r) (hc0 : IMem c0 c_r) (hlgc0 : IMem lgc0 (Real.log c_r / Real.log 2))
    (hx : IMem x r) (hok : (lgNear1 iv c0 lgc0 x).2 = true) :
    0 < r ∧ IMem (lgNear1 iv c0 lgc0 x).1 (Real.log r / Real.log 2) := by
  unfold lgNear1 at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · rename_i hpos
    simp only [hpos, and_self, ↓reduceIte] at hok ⊢
    split at hok
    · rename_i hsa
      simp only [hsa, ↓reduceIte] at hok ⊢
      have hrp : 0 < r := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hpos.1) scale_r_pos) hx.1
      refine ⟨hrp, ?_⟩
      set s_r : ℝ := (r - c_r) / (r + c_r)
      have hs_mem := iMem_div (iMem_sub hx hc0) (iMem_add hx hc0) hpos.2
      have hsa_mem := iMem_abs hs_mem
      have hs_lt : |s_r| < 1 / 2 := by
        have h1 : ((iAbs (iDiv (iSub' x c0) (iAdd x c0))).2 : ℝ) < (HALF_SCALE : ℝ) := Int.cast_lt.mpr hsa
        have h2 : (HALF_SCALE : ℝ) / SCALE_R = 1 / 2 := by
          have : (2 : Int) * HALF_SCALE = SCALE := by decide
          have : (2 : ℝ) * (HALF_SCALE : ℝ) = SCALE_R := by rw [← scale_cast]; exact_mod_cast this
          have := scale_r_ne; field_simp; linarith
        exact lt_of_le_of_lt hsa_mem.2 (by rw [← h2]; exact div_lt_div_of_pos_right h1 scale_r_pos)
      have hat := log_signed_atanh1 hs_lt
      have hrat : (1 + s_r) / (1 - s_r) = r / c_r := by
        have h1 : r + c_r ≠ 0 := by linarith
        have h2 : c_r ≠ 0 := hc0_pos.ne'
        have h1p : 1 + s_r = 2 * r / (r + c_r) := by simp only [s_r]; field_simp; ring
        have h1m : 1 - s_r = 2 * c_r / (r + c_r) := by simp only [s_r]; field_simp; ring
        rw [h1p, h1m]; field_simp
      rw [hrat, Real.log_div hrp.ne' hc0_pos.ne'] at hat
      have hs3_mem := iMem_mul (iMem_sq hs_mem) hsa_mem
      have hs3_eq : s_r ^ 2 * |s_r| = |s_r| ^ 3 := by rw [← sq_abs s_r]; ring
      rw [hs3_eq] at hs3_mem
      set rem_i := cdiv (8 * (iMul (iSq (iDiv (iSub' x c0) (iAdd x c0))) (iAbs (iDiv (iSub' x c0) (iAdd x c0)))).2) 9
      have hrem : (8 : ℝ) / 9 * |s_r| ^ 3 ≤ (rem_i : ℝ) / SCALE_R := by
        have hc := div_le_cdiv (a := 8 * (iMul (iSq (iDiv (iSub' x c0) (iAdd x c0))) (iAbs (iDiv (iSub' x c0) (iAdd x c0)))).2) (by decide : (0 : Int) < 9)
        have hmul : (8 : ℝ) / 9 * |s_r| ^ 3 ≤ (8 : ℝ) / 9 * (_ / SCALE_R) :=
          mul_le_mul_of_nonneg_left hs3_mem.2 (by norm_num)
        push_cast at hc
        calc (8 : ℝ) / 9 * |s_r| ^ 3 ≤ ((8 * (((iMul (iSq (iDiv (iSub' x c0) (iAdd x c0))) (iAbs (iDiv (iSub' x c0) (iAdd x c0)))).2 : Int) : ℝ)) / 9) / SCALE_R :=
              hmul.trans (le_of_eq (by ring))
          _ ≤ (rem_i : ℝ) / SCALE_R := div_le_div_of_nonneg_right hc scale_r_pos.le
      have ht2_mem := iMem_mulI hs_mem 2
      have hlnR : IMem ((iMulI (iDiv (iSub' x c0) (iAdd x c0)) 2).1 - rem_i,
                        (iMulI (iDiv (iSub' x c0) (iAdd x c0)) 2).2 + rem_i) (Real.log r - Real.log c_r) := by
        have hab := abs_le.mp hat
        simp only [IMem, Int.cast_sub, Int.cast_add, sub_div, add_div]
        push_cast [IMem] at ht2_mem
        exact ⟨by linarith [ht2_mem.1], by linarith [ht2_mem.2]⟩
      have htot := iMem_add hlgc0 (iMem_mul hlnR hiv)
      convert htot using 1
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    · simp at hok
  · simp at hok

def jZero : J := (iZero, iZero, iZero)
def jOne : J := (iOne, iZero, iZero)
def jVar : J := (iZero, iOne, iZero)
def jConst (c : I) : J := (c, iZero, iZero)
def jSub (x y : J) : Bool := iSub x.1 y.1 && iSub x.2.1 y.2.1 && iSub x.2.2 y.2.2
def jNeg (x : J) : J := (iNeg x.1, iNeg x.2.1, iNeg x.2.2)
def jAdd (x y : J) : J := (iAdd x.1 y.1, iAdd x.2.1 y.2.1, iAdd x.2.2 y.2.2)
def jSub' (x y : J) : J := (iSub' x.1 y.1, iSub' x.2.1 y.2.1, iSub' x.2.2 y.2.2)
def jMulI (x : J) (n : Int) : J := (iMulI x.1 n, iMulI x.2.1 n, iMulI x.2.2 n)
def jMulK (x : J) (k : I) : J := (iMul x.1 k, iMul x.2.1 k, iMul x.2.2 k)
def jVal (b : I) (x : J) : I := iAdd x.1 (iMul b (iAdd x.2.1 (iMul b x.2.2)))

def isZeroI : I → Bool
  | (Int.ofNat 0, Int.ofNat 0) => true
  | _ => false

def isZeroJ (x : J) : Bool := isZeroI x.1 && isZeroI x.2.1 && isZeroI x.2.2

lemma isZeroI_eq {x : I} (h : isZeroI x = true) : x = iZero := by
  unfold isZeroI at h; split at h <;> [rfl; exact Bool.noConfusion h]

lemma isZeroJ_iff (x : J) : isZeroJ x = true ↔ x = jZero := by
  constructor
  · intro h; rcases x with ⟨c, a, e⟩
    simp only [isZeroJ, Bool.and_eq_true] at h
    rw [isZeroI_eq h.1.1, isZeroI_eq h.1.2, isZeroI_eq h.2]; rfl
  · rintro rfl; rfl

def jMul (x y : J) : J :=
  match isZeroI x.1, isZeroI x.2.1, isZeroI x.2.2, isZeroI y.1, isZeroI y.2.1, isZeroI y.2.2 with
  | true, true, true, _, _, _ => jZero
  | _, _, _, true, true, true => jZero
  | true, _, _, true, _, _ =>
    let t1 := iAdd x.2.1 (iMul B_INT x.2.2)
    let t2 := iAdd y.2.1 (iMul B_INT y.2.2)
    (iZero, iZero, iMul t1 t2)
  | _, _, _, _, _, _ =>
    let t1 := iAdd x.2.1 (iMul B_INT x.2.2)
    let t2 := iAdd y.2.1 (iMul B_INT y.2.2)
    (iMul x.1 y.1,
     iAdd (iMul x.1 y.2.1) (iMul y.1 x.2.1),
     iAdd (iAdd (iMul x.1 y.2.2) (iMul y.1 x.2.2)) (iMul t1 t2))

lemma jMul_eq (x y : J) : jMul x y =
    (iMul x.1 y.1,
     iAdd (iMul x.1 y.2.1) (iMul y.1 x.2.1),
     iAdd (iAdd (iMul x.1 y.2.2) (iMul y.1 x.2.2))
       (iMul (iAdd x.2.1 (iMul B_INT x.2.2)) (iAdd y.2.1 (iMul B_INT y.2.2)))) := by
  have hz : ∀ z : I, iAdd iZero z = z := fun _ => rfl
  unfold jMul; split
  · rw [isZeroI_eq ‹isZeroI x.1 = true›, isZeroI_eq ‹isZeroI x.2.1 = true›, isZeroI_eq ‹isZeroI x.2.2 = true›]
    simp only [jZero, iMul_zero_left, iMul_zero_right, hz]
  · rw [isZeroI_eq ‹isZeroI y.1 = true›, isZeroI_eq ‹isZeroI y.2.1 = true›, isZeroI_eq ‹isZeroI y.2.2 = true›]
    simp only [jZero, iMul_zero_left, iMul_zero_right, hz]
  · rw [isZeroI_eq ‹isZeroI x.1 = true›, isZeroI_eq ‹isZeroI y.1 = true›]
    simp only [iMul_zero_left, hz]
  · rfl

def jSq (x : J) : J :=
  let t := iAdd x.2.1 (iMul B_INT x.2.2)
  (iSq x.1, iMulI (iMul x.1 x.2.1) 2, iAdd (iMulI (iMul x.1 x.2.2) 2) (iSq t))

def JMem (j : J) (f : ℝ → ℝ) : Prop :=
  ∃ c a : ℝ, IMem j.1 c ∧ IMem j.2.1 a ∧
    ∀ b : ℝ, IMem B_INT b → ∃ e : ℝ, IMem j.2.2 e ∧ f b = c + a * b + e * b ^ 2

def JGe (j : J) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, JMem j g ∧ ∀ b : ℝ, IMem B_INT b → g b ≤ f b

lemma jMem_sub {x y : J} {f : ℝ → ℝ} (h : jSub x y = true) (hx : JMem x f) : JMem y f := by
  simp only [jSub, Bool.and_eq_true] at h
  obtain ⟨c, a, hc, ha, he⟩ := hx
  exact ⟨c, a, iSub_sound h.1.1 hc, iSub_sound h.1.2 ha,
    fun b hb => let ⟨e, hm, eq⟩ := he b hb; ⟨e, iSub_sound h.2 hm, eq⟩⟩

lemma jGe_sub {x y : J} {f : ℝ → ℝ} (h : jSub x y = true) (hx : JGe x f) : JGe y f :=
  let ⟨g, hg, hle⟩ := hx; ⟨g, jMem_sub h hg, hle⟩

lemma jGe_of_jMem {x : J} {f : ℝ → ℝ} (h : JMem x f) : JGe x f := ⟨f, h, fun _ _ => le_rfl⟩

lemma jMem_zero : JMem jZero (fun _ => 0) :=
  ⟨0, 0, iMem_zero, iMem_zero, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMem_one : JMem jOne (fun _ => 1) :=
  ⟨1, 0, iMem_one, iMem_zero, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMem_var : JMem jVar (fun b => b) :=
  ⟨0, 1, iMem_zero, iMem_one, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMem_const {c : I} {r : ℝ} (hc : IMem c r) : JMem (jConst c) (fun _ => r) :=
  ⟨r, 0, hc, iMem_zero, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMem_neg {x : J} {f : ℝ → ℝ} (hx : JMem x f) : JMem (jNeg x) (fun b => -f b) := by
  obtain ⟨c, a, hc, ha, he⟩ := hx
  exact ⟨-c, -a, iMem_neg hc, iMem_neg ha,
    fun b hb => let ⟨e, hm, eq⟩ := he b hb; ⟨-e, iMem_neg hm, by dsimp only; rw [eq]; ring⟩⟩

lemma jMem_add {x y : J} {f g : ℝ → ℝ} (hx : JMem x f) (hy : JMem y g) :
    JMem (jAdd x y) (fun b => f b + g b) := by
  obtain ⟨c1, a1, hc1, ha1, he1⟩ := hx; obtain ⟨c2, a2, hc2, ha2, he2⟩ := hy
  exact ⟨c1 + c2, a1 + a2, iMem_add hc1 hc2, iMem_add ha1 ha2, fun b hb =>
    let ⟨e1, hm1, eq1⟩ := he1 b hb; let ⟨e2, hm2, eq2⟩ := he2 b hb
    ⟨e1 + e2, iMem_add hm1 hm2, by dsimp only; rw [eq1, eq2]; ring⟩⟩

lemma jMem_sub' {x y : J} {f g : ℝ → ℝ} (hx : JMem x f) (hy : JMem y g) :
    JMem (jSub' x y) (fun b => f b - g b) := by
  obtain ⟨c1, a1, hc1, ha1, he1⟩ := hx; obtain ⟨c2, a2, hc2, ha2, he2⟩ := hy
  exact ⟨c1 - c2, a1 - a2, iMem_sub hc1 hc2, iMem_sub ha1 ha2, fun b hb =>
    let ⟨e1, hm1, eq1⟩ := he1 b hb; let ⟨e2, hm2, eq2⟩ := he2 b hb
    ⟨e1 - e2, iMem_sub hm1 hm2, by dsimp only; rw [eq1, eq2]; ring⟩⟩

lemma jMem_mulI {x : J} {f : ℝ → ℝ} (hx : JMem x f) (n : Int) :
    JMem (jMulI x n) (fun b => f b * (n : ℝ)) := by
  obtain ⟨c, a, hc, ha, he⟩ := hx
  exact ⟨c * n, a * n, iMem_mulI hc n, iMem_mulI ha n,
    fun b hb => let ⟨e, hm, eq⟩ := he b hb; ⟨e * n, iMem_mulI hm n, by dsimp only; rw [eq]; ring⟩⟩

lemma jMem_mulK {x : J} {k : I} {f : ℝ → ℝ} {r : ℝ} (hx : JMem x f) (hk : IMem k r) :
    JMem (jMulK x k) (fun b => f b * r) := by
  obtain ⟨c, a, hc, ha, he⟩ := hx
  exact ⟨c * r, a * r, iMem_mul hc hk, iMem_mul ha hk,
    fun b hb => let ⟨e, hm, eq⟩ := he b hb; ⟨e * r, iMem_mul hm hk, by dsimp only; rw [eq]; ring⟩⟩

lemma jMem_mul {x y : J} {f g : ℝ → ℝ} (hx : JMem x f) (hy : JMem y g) :
    JMem (jMul x y) (fun b => f b * g b) := by
  rw [jMul_eq]
  obtain ⟨c1, a1, hc1, ha1, he1⟩ := hx; obtain ⟨c2, a2, hc2, ha2, he2⟩ := hy
  refine ⟨c1 * c2, c1 * a2 + c2 * a1, iMem_mul hc1 hc2, iMem_add (iMem_mul hc1 ha2) (iMem_mul hc2 ha1),
    fun b hb => ?_⟩
  obtain ⟨e1, hm1, eq1⟩ := he1 b hb; obtain ⟨e2, hm2, eq2⟩ := he2 b hb
  refine ⟨c1 * e2 + c2 * e1 + (a1 + b * e1) * (a2 + b * e2),
    iMem_add (iMem_add (iMem_mul hc1 hm2) (iMem_mul hc2 hm1))
      (iMem_mul (iMem_add ha1 (iMem_mul hb hm1)) (iMem_add ha2 (iMem_mul hb hm2))),
    by dsimp only; rw [eq1, eq2]; ring⟩

lemma jMem_sq {x : J} {f : ℝ → ℝ} (hx : JMem x f) : JMem (jSq x) (fun b => (f b) ^ 2) := by
  obtain ⟨c, a, hc, ha, he⟩ := hx
  refine ⟨c ^ 2, c * a * 2, iMem_sq hc, iMem_mulI (iMem_mul hc ha) 2, fun b hb => ?_⟩
  obtain ⟨e, hm, eq⟩ := he b hb
  exact ⟨c * e * 2 + (a + b * e) ^ 2,
    iMem_add (iMem_mulI (iMem_mul hc hm) 2) (iMem_sq (iMem_add ha (iMem_mul hb hm))),
    by dsimp only; rw [eq]; ring⟩

lemma jVal_mem {x : J} {f : ℝ → ℝ} (hx : JMem x f) {b : ℝ} (hb : IMem B_INT b) :
    IMem (jVal B_INT x) (f b) := by
  obtain ⟨c, a, hc, ha, he⟩ := hx
  obtain ⟨e, hm, eq⟩ := he b hb
  rw [eq, show c + a * b + e * b ^ 2 = c + b * (a + b * e) by ring]
  exact iMem_add hc (iMem_mul hb (iMem_add ha (iMem_mul hb hm)))

lemma jGe_add {x y : J} {f g : ℝ → ℝ} (hx : JGe x f) (hy : JGe y g) :
    JGe (jAdd x y) (fun b => f b + g b) :=
  let ⟨f', hf', hf⟩ := hx; let ⟨g', hg', hg⟩ := hy
  ⟨fun b => f' b + g' b, jMem_add hf' hg', fun b hb => add_le_add (hf b hb) (hg b hb)⟩

lemma jGe_sub_mem {x y : J} {f g : ℝ → ℝ} (hx : JGe x f) (hy : JMem y g) :
    JGe (jSub' x y) (fun b => f b - g b) :=
  let ⟨f', hf', hf⟩ := hx
  ⟨fun b => f' b - g b, jMem_sub' hf' hy, fun b hb => sub_le_sub_right (hf b hb) _⟩

lemma jGe_mul_nonneg {x y : J} {p f : ℝ → ℝ} (hx : JMem x p)
    (hp : ∀ b, IMem B_INT b → 0 ≤ p b) (hy : JGe y f) :
    JGe (jMul x y) (fun b => p b * f b) :=
  let ⟨f', hf', hf⟩ := hy
  ⟨fun b => p b * f' b, jMem_mul hx hf', fun b hb => mul_le_mul_of_nonneg_left (hf b hb) (hp b hb)⟩

lemma jGe_mulI_nonneg {x : J} {f : ℝ → ℝ} (hx : JGe x f) {n : Int} (hn : 0 ≤ n) :
    JGe (jMulI x n) (fun b => f b * (n : ℝ)) :=
  let ⟨f', hf', hf⟩ := hx
  ⟨fun b => f' b * n, jMem_mulI hf' n,
    fun b hb => mul_le_mul_of_nonneg_right (hf b hb) (by exact_mod_cast hn)⟩

lemma jGe_mono {x : J} {f g : ℝ → ℝ} (hx : JGe x f) (hle : ∀ b, IMem B_INT b → f b ≤ g b) :
    JGe x g :=
  let ⟨f', hf', hf⟩ := hx; ⟨f', hf', fun b hb => (hf b hb).trans (hle b hb)⟩

lemma iMem_between {x : I} {a b r : ℝ} (ha : IMem x a) (hb : IMem x b) (h1 : a ≤ r) (h2 : r ≤ b) :
    IMem x r := ⟨ha.1.trans h1, h2.trans hb.2⟩

lemma iMem_self_lo {x : I} (hne : x.1 ≤ x.2) : IMem x ((x.1 : ℝ) / SCALE_R) :=
  ⟨le_rfl, div_le_div_of_nonneg_right (Int.cast_le.mpr hne) scale_r_pos.le⟩

lemma iMem_self_hi {x : I} (hne : x.1 ≤ x.2) : IMem x ((x.2 : ℝ) / SCALE_R) :=
  ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hne) scale_r_pos.le, le_rfl⟩

lemma iMem_le_bounds {x : I} {r : ℝ} (hx : IMem x r) : x.1 ≤ x.2 := by
  have h := hx.1.trans hx.2
  rw [div_le_div_iff_of_pos_right scale_r_pos] at h
  exact Int.cast_le.mp h

lemma b_pos_of_mem {b : ℝ} (hb : IMem B_INT b) : 0 < b := by
  have h0 : (0 : Int) < B_LO_I.1 := by decide
  exact lt_of_lt_of_le (div_pos (Int.cast_pos.mpr h0) scale_r_pos) hb.1

def logj1 (iv : I) (x : J) : J × Bool :=
  let v := jVal B0_INT x
  let d2 := iMulI (iSq v) 2
  if x.1 == iOne && decide (0 < v.1) && decide (0 < d2.1) then
    let t := iAdd x.2.1 (iMul B_INT x.2.2)
    let rem := iDiv (iSq t) d2
    ((iZero, iMul x.2.1 iv, iMul iv (iSub' x.2.2 rem)), true)
  else (jZero, false)

lemma logj1_sound {iv : I} {x : J} {f : ℝ → ℝ}
    (hiv : IMem iv (Real.log 2)⁻¹) (hx : JMem x f) (hok : (logj1 iv x).2 = true) :
    (∀ b, IMem B_INT b → 0 < f b) ∧
    JMem (logj1 iv x).1 (fun b => Real.log (f b) / Real.log 2) := by
  unfold logj1 at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · rename_i hcond
    simp only [hcond, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    obtain ⟨c, a, hc, ha, he⟩ := hx
    have hc1 : c = 1 := by
      rw [hcond.1.1] at hc
      simp only [IMem, iOne, scale_cast, div_self scale_r_ne] at hc; linarith
    subst hc1
    set v := jVal B0_INT x
    set vlo : ℝ := (v.1 : ℝ) / SCALE_R
    set vhi : ℝ := (v.2 : ℝ) / SCALE_R
    have hv_lo : 0 < vlo := div_pos (Int.cast_pos.mpr hcond.1.2) scale_r_pos
    have h1_mem : IMem v 1 := by
      have hb0 : IMem B_INT B_LO_R := iMem_B_of_Icc le_rfl (by norm_num [B_LO_R, B_HI_R])
      obtain ⟨e0, hm0, _⟩ := he B_LO_R hb0
      rw [show (1 : ℝ) = 1 + 0 * (a + 0 * e0) by ring]
      exact iMem_add hc (iMem_mul iMem_B0_zero (iMem_add ha (iMem_mul iMem_B0_zero hm0)))
    have hv_le : v.1 ≤ v.2 := iMem_le_bounds h1_mem
    have hv_lo_m : IMem v vlo := iMem_self_lo hv_le
    have hv_hi_m : IMem v vhi := iMem_self_hi hv_le
    have hf_in : ∀ b, IMem B_INT b → IMem v (f b) := by
      intro b hb; obtain ⟨e, hm, eq⟩ := he b hb
      rw [eq, show 1 + a * b + e * b ^ 2 = 1 + b * (a + b * e) by ring]
      exact iMem_add hc (iMem_mul (iMem_B0_of_B hb) (iMem_add ha (iMem_mul (iMem_B0_of_B hb) hm)))
    refine ⟨fun b hb => lt_of_lt_of_le hv_lo (hf_in b hb).1, 0, a * (Real.log 2)⁻¹,
      iMem_zero, iMem_mul ha hiv, fun b hb => ?_⟩
    obtain ⟨e, hm, eq⟩ := he b hb
    set tb : ℝ := a + b * e
    have htb_m : IMem (iAdd x.2.1 (iMul B_INT x.2.2)) tb := iMem_add ha (iMem_mul hb hm)
    have hbp : 0 < b := b_pos_of_mem hb
    have hb2p : 0 < b ^ 2 := sq_pos_of_pos hbp
    have hfy : f b - 1 = b * tb := by simp only [tb]; linarith
    have htay := log_taylor_pos hv_lo h1_mem (hf_in b hb)
    rw [Real.log_one, sub_zero, div_one, hfy, mul_pow] at htay
    set rb : ℝ := -(Real.log (f b) - b * tb) / b ^ 2
    have hrb_lo : tb ^ 2 / (vhi ^ 2 * 2) ≤ rb := by
      simp only [rb]; rw [le_div_iff₀ hb2p]
      have hrew : tb ^ 2 / (vhi ^ 2 * 2) * b ^ 2 = b ^ 2 * tb ^ 2 / (2 * ((v.2 : ℝ) / SCALE_R) ^ 2) := by
        simp only [vhi]; ring
      linarith [htay.2]
    have hrb_hi : rb ≤ tb ^ 2 / (vlo ^ 2 * 2) := by
      simp only [rb]; rw [div_le_iff₀ hb2p]
      have hrew : tb ^ 2 / (vlo ^ 2 * 2) * b ^ 2 = b ^ 2 * tb ^ 2 / (2 * vlo ^ 2) := by ring
      linarith [htay.1]
    have hd_lo : IMem (iMulI (iSq v) 2) (vlo ^ 2 * 2) := iMem_mulI (iMem_sq hv_lo_m) 2
    have hd_hi : IMem (iMulI (iSq v) 2) (vhi ^ 2 * 2) := iMem_mulI (iMem_sq hv_hi_m) 2
    have hrb_m : IMem (iDiv (iSq (iAdd x.2.1 (iMul B_INT x.2.2))) (iMulI (iSq v) 2)) rb :=
      iMem_between (iMem_div (iMem_sq htb_m) hd_hi hcond.2) (iMem_div (iMem_sq htb_m) hd_lo hcond.2)
        hrb_lo hrb_hi
    refine ⟨(Real.log 2)⁻¹ * (e - rb), iMem_mul hiv (iMem_sub hm hrb_m), ?_⟩
    have hl2 := log2_ne
    have hlog_eq : Real.log (f b) = a * b + (e - rb) * b ^ 2 := by
      have hbn : b ≠ 0 := (b_pos_of_mem hb).ne'
      simp only [rb, tb]; field_simp; ring
    dsimp only; rw [hlog_eq, div_eq_mul_inv]; ring
  · simp at hok

abbrev Anchor := I × I × I × I

def AnchorOk (anc : Anchor) : Prop :=
  0 < (anc.1.1 : ℝ) ∧
  ∀ c : ℝ, IMem anc.1 c →
    0 < c ∧
    IMem anc.2.1 (Real.log c / Real.log 2) ∧
    IMem anc.2.2.1 (entTerm c) ∧
    IMem anc.2.2.2 (entTermDeriv c)

def mkAnchor (ln2 iv c0 : I) (terms : Nat) (tail : Int) : Anchor × Bool :=
  let lg := logAtI ln2 c0 terms tail
  let hc := iMulI (iMul (iSq c0) lg.1) (-2)
  let hpc := iMulI (iMul c0 (iAdd (iMulI lg.1 2) iv)) (-2)
  ((c0, lg.1, hc, hpc), decide (0 < c0.1) && lg.2)

lemma mkAnchor_sound {ln2 iv c0 : I} {terms : Nat} {tail : Int}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (htail : 9 * SCALE ≤ 4 * ((2 * terms + 1 : Nat) : Int) * (3 : Int) ^ (2 * terms + 1) * tail)
    (hok : (mkAnchor ln2 iv c0 terms tail).2 = true) :
    AnchorOk (mkAnchor ln2 iv c0 terms tail).1 := by
  unfold mkAnchor at hok ⊢; unfold AnchorOk; dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨by exact_mod_cast hok.1, fun c hc0 => ?_⟩
  obtain ⟨hpos, hlg⟩ := logAtI_sound hln2 htail hc0 hok.2
  have hsq_log : Real.log (c ^ 2) = 2 * Real.log c := by rw [Real.log_pow]; norm_num
  have hhc : entTerm c = c ^ 2 * (Real.log c / Real.log 2) * ((-2 : Int) : ℝ) := by
    simp only [entTerm, hpos.ne', ↓reduceIte, hsq_log, Int.cast_neg, Int.cast_ofNat]; ring
  have hhpc : entTermDeriv c = c * (Real.log c / Real.log 2 * ((2 : Int) : ℝ) + (Real.log 2)⁻¹) * ((-2 : Int) : ℝ) := by
    simp only [entTermDeriv, hpos.ne', ↓reduceIte, hsq_log, Int.cast_neg, Int.cast_ofNat]
    have hl := log2_ne; field_simp
  exact ⟨hpos, hlg, hhc ▸ iMem_mulI (iMem_mul (iMem_sq hc0) hlg) (-2),
    hhpc ▸ iMem_mulI (iMem_mul hc0 (iMem_add (iMem_mulI hlg 2) hiv)) (-2)⟩

lemma anchorOk_witness {anc : Anchor} (hanc : AnchorOk anc) (hne : anc.1.1 ≤ anc.1.2) :
    ∃ c_r : ℝ, 0 < c_r ∧ IMem anc.1 c_r ∧ IMem anc.2.1 (Real.log c_r / Real.log 2) := by
  have hm := iMem_self_lo hne
  have h := hanc.2 _ hm
  exact ⟨_, h.1, hm, h.2.1⟩

def hjNear (iv : I) (anc : Anchor) (x : J) : J × Bool :=
  let v := jVal B0_INT x
  let va := iAbs v
  let lgv := lgNear1 iv anc.1 anc.2.1 va
  if decide (0 < v.1 ∨ v.2 < 0) && lgv.2 then
    let t := iAdd x.2.1 (iMul B_INT x.2.2)
    let k2 := iSub' (iMulI lgv.1 (-2)) (iMulI iv 3)
    let e2 := iMul k2 (iSq t)
    if x.1 == anc.1 then
      ((anc.2.2.1, iMul anc.2.2.2 x.2.1, iAdd (iMul anc.2.2.2 x.2.2) e2), true)
    else if x.1 == iNeg anc.1 then
      let hp := iNeg anc.2.2.2
      ((anc.2.2.1, iMul hp x.2.1, iAdd (iMul hp x.2.2) e2), true)
    else
      let lgc := lgNear1 iv anc.1 anc.2.1 (iAbs x.1)
      let hc := iMulI (iMul (iSq x.1) lgc.1) (-2)
      let hp := iMulI (iMul x.1 (iAdd (iMulI lgc.1 2) iv)) (-2)
      ((hc, iMul hp x.2.1, iAdd (iMul hp x.2.2) e2), lgc.2)
  else (jZero, false)

lemma hjNear_sound {iv : I} {anc : Anchor} {x : J} {f : ℝ → ℝ}
    (hiv : IMem iv (Real.log 2)⁻¹) (hanc : AnchorOk anc) (hne : anc.1.1 ≤ anc.1.2)
    (hx : JMem x f) (hok : (hjNear iv anc x).2 = true) :
    JMem (hjNear iv anc x).1 (fun b => entTerm (f b)) := by
  obtain ⟨c_r, hc_r_pos, hc_r_m, hc_r_lg⟩ := anchorOk_witness hanc hne
  unfold hjNear at hok ⊢; dsimp only at hok ⊢
  set v := jVal B0_INT x
  set va := iAbs v
  set lgv := lgNear1 iv anc.1 anc.2.1 va
  split at hok
  · rename_i hcond
    simp only [hcond, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨c, a, hc, ha, he⟩ := hx
    have hc_v : IMem v c := by
      obtain ⟨e0, hm0, _⟩ := he B_LO_R (iMem_B_of_Icc le_rfl (by norm_num [B_LO_R, B_HI_R]))
      rw [show c = c + 0 * (a + 0 * e0) by ring]
      exact iMem_add hc (iMem_mul iMem_B0_zero (iMem_add ha (iMem_mul iMem_B0_zero hm0)))
    have hca : IMem va |c| := iMem_abs hc_v
    have hva_le : va.1 ≤ va.2 := iMem_le_bounds hca
    obtain ⟨hca_pos, _⟩ := lgNear1_sound hiv hc_r_pos hc_r_m hc_r_lg hca hcond.2
    obtain ⟨hvlo_pos, hlgv_lo⟩ := lgNear1_sound hiv hc_r_pos hc_r_m hc_r_lg (iMem_self_lo hva_le) hcond.2
    obtain ⟨_, hlgv_hi⟩ := lgNear1_sound hiv hc_r_pos hc_r_m hc_r_lg (iMem_self_hi hva_le) hcond.2
    have hcore : ∀ (hcI hpI : I), IMem hcI (entTerm c) → IMem hpI (entTermDeriv c) →
        JMem (hcI, iMul hpI x.2.1, iAdd (iMul hpI x.2.2)
          (iMul (iSub' (iMulI lgv.1 (-2)) (iMulI iv 3)) (iSq (iAdd x.2.1 (iMul B_INT x.2.2)))))
          (fun b => entTerm (f b)) := by
      intro hcI hpI hcm hpm
      refine ⟨entTerm c, entTermDeriv c * a, hcm, iMem_mul hpm ha, fun b hb => ?_⟩
      obtain ⟨e, hm, eq⟩ := he b hb
      have hfv : IMem v (f b) := by
        rw [eq, show c + a * b + e * b ^ 2 = c + b * (a + b * e) by ring]
        exact iMem_add hc (iMem_mul (iMem_B0_of_B hb) (iMem_add ha (iMem_mul (iMem_B0_of_B hb) hm)))
      have hfa : IMem va |f b| := iMem_abs hfv
      have hsign : 0 ≤ c * f b := by
        rcases hcond.1 with hvp | hvn
        · have hp : (0 : ℝ) < (v.1 : ℝ) / SCALE_R := div_pos (Int.cast_pos.mpr hvp) scale_r_pos
          exact mul_nonneg (hp.trans_le hc_v.1).le (hp.trans_le hfv.1).le
        · have hn : (v.2 : ℝ) / SCALE_R < 0 := div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hvn) scale_r_pos
          exact mul_nonneg_of_nonpos_of_nonpos (hc_v.2.trans hn.le) (hfv.2.trans hn.le)
      have htay := entTerm_taylor_same_sign hvlo_pos hca hfa hsign
      set tb : ℝ := a + b * e
      have hfy : f b - c = b * tb := by simp only [tb]; linarith
      rw [hfy, mul_pow] at htay
      have hb2p : 0 < b ^ 2 := sq_pos_of_pos (b_pos_of_mem hb)
      set rb : ℝ := (entTerm (f b) - entTerm c - b * tb * entTermDeriv c) / b ^ 2
      have hk_lo : IMem (iSub' (iMulI lgv.1 (-2)) (iMulI iv 3))
          (-(3 / Real.log 2 + 2 * (Real.log ((va.2 : ℝ) / SCALE_R) / Real.log 2))) := by
        convert iMem_sub (iMem_mulI hlgv_hi (-2)) (iMem_mulI hiv 3) using 1
        push_cast; rw [div_eq_mul_inv]; ring
      have hk_hi : IMem (iSub' (iMulI lgv.1 (-2)) (iMulI iv 3))
          (-(3 / Real.log 2 + 2 * (Real.log ((va.1 : ℝ) / SCALE_R) / Real.log 2))) := by
        convert iMem_sub (iMem_mulI hlgv_lo (-2)) (iMem_mulI hiv 3) using 1
        push_cast; rw [div_eq_mul_inv]; ring
      have htb_m : IMem (iAdd x.2.1 (iMul B_INT x.2.2)) tb := iMem_add ha (iMem_mul hb hm)
      have hrb_lo : (-(3 / Real.log 2 + 2 * (Real.log ((va.2 : ℝ) / SCALE_R) / Real.log 2))) * tb ^ 2 ≤ rb := by
        simp only [rb]; rw [le_div_iff₀ hb2p]; linarith [htay.1]
      have hrb_hi : rb ≤ (-(3 / Real.log 2 + 2 * (Real.log ((va.1 : ℝ) / SCALE_R) / Real.log 2))) * tb ^ 2 := by
        simp only [rb]; rw [div_le_iff₀ hb2p]; linarith [htay.2]
      have hrb_m := iMem_between (iMem_mul hk_lo (iMem_sq htb_m)) (iMem_mul hk_hi (iMem_sq htb_m)) hrb_lo hrb_hi
      refine ⟨entTermDeriv c * e + rb, iMem_add (iMem_mul hpm hm) hrb_m, ?_⟩
      have hbn : b ≠ 0 := (b_pos_of_mem hb).ne'
      simp only [rb, tb]; field_simp; ring
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, abs_zero] at hca_pos; linarith
    have hc_log : Real.log (c ^ 2) = 2 * Real.log |c| := by rw [← sq_abs c, Real.log_pow]; norm_num
    split at hok
    · rename_i heq1
      simp only [heq1, ↓reduceIte] at ⊢
      rw [beq_iff_eq] at heq1
      have hm := hanc.2 c (heq1 ▸ hc)
      exact hcore _ _ hm.2.2.1 hm.2.2.2
    · rename_i hne1
      simp only [hne1] at hok ⊢
      split at hok
      · rename_i heq2
        simp only [heq2, ↓reduceIte] at ⊢
        rw [beq_iff_eq] at heq2
        have hnc : IMem anc.1 (-c) := by
          have := iMem_neg (heq2 ▸ hc); rw [iNeg_eq, iNeg_eq] at this; simpa using this
        have hm := hanc.2 (-c) hnc
        refine hcore _ _ (by rw [← entTerm_even]; exact hm.2.2.1) ?_
        have := iMem_neg hm.2.2.2; rwa [entTermDeriv_neg, neg_neg] at this
      · rename_i hne2
        simp only [hne2] at hok ⊢
        obtain ⟨_, hlgc⟩ := lgNear1_sound hiv hc_r_pos hc_r_m hc_r_lg (iMem_abs hc) hok
        refine hcore _ _ ?_ ?_
        · convert iMem_mulI (iMem_mul (iMem_sq hc) hlgc) (-2) using 1
          simp only [entTerm, hc_ne, ↓reduceIte, hc_log]; push_cast; ring
        · convert iMem_mulI (iMem_mul hc (iMem_add (iMem_mulI hlgc 2) hiv)) (-2) using 1
          simp only [entTermDeriv, hc_ne, ↓reduceIte, hc_log]; push_cast; have := log2_ne; field_simp
  · simp at hok

def TAIL8 : Int := cdiv (9 * SCALE) (68 * (3 : Int) ^ 17)

lemma tail8_ok : 9 * SCALE ≤ 4 * ((2 * 8 + 1 : Nat) : Int) * (3 : Int) ^ (2 * 8 + 1) * TAIL8 := by decide

lemma tail34_ok : 9 * SCALE ≤ 4 * ((2 * 34 + 1 : Nat) : Int) * (3 : Int) ^ (2 * 34 + 1) * 1 := by decide

def hjZero (ln2 lgB : I) (x : J) : J × Bool :=
  if x.1 == iZero then
    let t := iAdd x.2.1 (iMul B_INT x.2.2)
    let ta := iAbs t
    let sub2 := iMulI (iMul (iSq t) lgB) 2
    if 0 < ta.1 then
      let lt := logAtI ln2 ta 8 TAIL8
      let ent := iMulI (iMul (iSq t) lt.1) (-2)
      ((iZero, iZero, iSub' ent sub2), lt.2)
    else if ta.2 ≤ HALF_SCALE then
      if ta.2 == 0 then
        ((iZero, iZero, iSub' iZero sub2), true)
      else
        let zi : I := (ta.2, ta.2)
        let lz := logAtPos ln2 ta.2 8 TAIL8
        let hz := iMulI (iMul (iSq zi) lz.1) (-2)
        ((iZero, iZero, iSub' (0, hz.2) sub2), lz.2)
    else (jZero, false)
  else (jZero, false)

lemma hjZero_sound {ln2 lgB : I} {x : J} {f : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2))
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hx : JMem x f) (hok : (hjZero ln2 lgB x).2 = true) :
    JMem (hjZero ln2 lgB x).1 (fun b => entTerm (f b)) := by
  unfold hjZero at hok ⊢; dsimp only at hok ⊢
  split at hok
  · rename_i hz
    simp only [hz, ↓reduceIte] at hok ⊢
    rw [beq_iff_eq] at hz
    obtain ⟨c, a, hc, ha, he⟩ := hx
    have hc0 : c = 0 := by rw [hz] at hc; simp only [IMem, iZero, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at hc; linarith
    subst hc0
    set t := iAdd x.2.1 (iMul B_INT x.2.2)
    set ta := iAbs t
    set sub2 := iMulI (iMul (iSq t) lgB) 2
    have hfin : ∀ (entI : I),
        (∀ tb : ℝ, IMem t tb → IMem entI (entTerm tb)) →
        JMem (iZero, iZero, iSub' entI sub2) (fun b => entTerm (f b)) := by
      intro entI hent
      refine ⟨0, 0, iMem_zero, iMem_zero, fun b hb => ?_⟩
      obtain ⟨e, hm, eq⟩ := he b hb
      set tb : ℝ := a + b * e
      have htb : IMem t tb := iMem_add ha (iMem_mul hb hm)
      have hbp : 0 < b := b_pos_of_mem hb
      have hsub : IMem sub2 (tb ^ 2 * (Real.log b / Real.log 2) * ((2 : Int) : ℝ)) :=
        iMem_mulI (iMem_mul (iMem_sq htb) (hlgB b hb)) 2
      refine ⟨entTerm tb - tb ^ 2 * (Real.log b / Real.log 2) * ((2 : Int) : ℝ),
        iMem_sub (hent tb htb) hsub, ?_⟩
      have hfb : f b = b * tb := by simp only [tb]; linarith
      dsimp only; rw [hfb, entTerm_mul]
      have heb : entTerm b = -(b ^ 2 * (2 * Real.log b / Real.log 2)) := by
        simp only [entTerm, hbp.ne', ↓reduceIte, Real.log_pow]; norm_num
      rw [heb]; push_cast; ring
    split at hok
    · rename_i hpos
      simp only [hpos, ↓reduceIte] at hok ⊢
      refine hfin _ (fun tb htb => ?_)
      obtain ⟨habsp, hlg⟩ := logAtI_sound hln2 tail8_ok (iMem_abs htb) hok
      have htne : tb ≠ 0 := by intro h0; rw [h0, abs_zero] at habsp; linarith
      convert iMem_mulI (iMem_mul (iMem_sq htb) hlg) (-2) using 1
      have hsq : Real.log (tb ^ 2) = 2 * Real.log |tb| := by rw [← sq_abs tb, Real.log_pow]; norm_num
      simp only [entTerm, htne, ↓reduceIte, hsq]; push_cast; ring
    · rename_i hnpos
      simp only [hnpos, ↓reduceIte] at hok ⊢
      split at hok
      · rename_i hle_half
        simp only [hle_half, ↓reduceIte] at hok ⊢
        have hhalf_eq : (HALF_SCALE : ℝ) / SCALE_R = 1 / 2 := by
          have : (2 : Int) * HALF_SCALE = SCALE := by decide
          have : (2 : ℝ) * (HALF_SCALE : ℝ) = SCALE_R := by rw [← scale_cast]; exact_mod_cast this
          have := scale_r_ne; field_simp; linarith
        split at hok
        · rename_i hz2
          simp only [hz2, ↓reduceIte] at ⊢
          rw [beq_iff_eq] at hz2
          refine hfin _ (fun tb htb => ?_)
          have ha_m := (iMem_abs htb).2
          change |tb| ≤ (ta.2 : ℝ) / SCALE_R at ha_m
          rw [hz2] at ha_m
          have ht0 : tb = 0 := abs_eq_zero.mp (by simp only [Int.cast_zero, zero_div] at ha_m; linarith [abs_nonneg tb])
          rw [ht0, entTerm_zero']; exact iMem_zero
        · rename_i hnz2
          simp only [hnz2] at hok ⊢
          refine hfin _ (fun tb htb => ?_)
          have ha_m := iMem_abs htb
          obtain ⟨hzp, hlgz⟩ := logAtPos_sound hln2 tail8_ok hok
          set zr : ℝ := (ta.2 : ℝ) / SCALE_R
          have hzm : IMem (ta.2, ta.2) zr := ⟨le_rfl, le_rfl⟩
          have hhz : IMem (iMulI (iMul (iSq (ta.2, ta.2)) (logAtPos ln2 ta.2 8 TAIL8).1) (-2)) (entTerm zr) := by
            convert iMem_mulI (iMem_mul (iMem_sq hzm) hlgz) (-2) using 1
            have hsq : Real.log (zr ^ 2) = 2 * Real.log zr := by rw [Real.log_pow]; norm_num
            simp only [entTerm, hzp.ne', ↓reduceIte, hsq]; push_cast; ring
          have hz_half : zr ≤ 1 / 2 := by
            rw [← hhalf_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hle_half) scale_r_pos.le
          have hmono1 := entTerm_mono_on_half ⟨le_rfl, by norm_num⟩ ⟨abs_nonneg tb, ha_m.2.trans hz_half⟩ (abs_nonneg tb)
          have hmono2 := entTerm_mono_on_half ⟨abs_nonneg tb, ha_m.2.trans hz_half⟩ ⟨hzp.le, hz_half⟩ ha_m.2
          rw [entTerm_zero'] at hmono1
          rw [show entTerm |tb| = entTerm tb by rcases le_or_gt 0 tb with h | h <;> simp [abs_of_nonneg, abs_of_neg, entTerm_even, h]] at hmono1 hmono2
          exact ⟨by simp only [Int.cast_zero, zero_div]; exact hmono1, hmono2.trans hhz.2⟩
      · simp at hok
  · simp at hok

def edgeStep (iv : I) (t : J) (acc : J × J × Bool) : J × J × Bool :=
  if t == jZero then acc
  else
    let tp := jAdd jOne t
    let tm := jSub' jOne t
    let lp := logj1 iv tp
    let lm := logj1 iv tm
    let term := jAdd lp.1 (jMulK (jAdd (jMul tp lp.1) (jMul tm lm.1)) HALF_INT)
    (jMul acc.1 tp, jAdd acc.2.1 term, acc.2.2 && lp.2 && lm.2)

def edgeFold (iv : I) (ts : List J) : J × J × Bool :=
  let r := ts.foldl (fun acc t => edgeStep iv t acc) (jConst Q_INT, jZero, true)
  (r.1, jSub' (jConst (iExact 16)) r.2.1, r.2.2)

def edge0 (iv : I) (xU xV : J) : J × J × Bool :=
  let nxU := jNeg xU
  edgeFold iv [nxU, nxU, nxU, nxU, xV, xV, xV, xV]

def edge1 (iv : I) (x0 xU xV : J) : J × J × Bool :=
  let nx0 := jNeg x0; let nxU := jNeg xU; let nxV := jNeg xV
  edgeFold iv [nx0, nxU, xU, xU, nxV, xV, nxV, xV]

def edge4 (iv : I) (x0 xU xV : J) : J × J × Bool :=
  let nxU := jNeg xU; let nxV := jNeg xV
  edgeFold iv [x0, nxU, xU, nxU, nxV, xU, nxV, xV]

noncomputable def edgeTermR (t : ℝ) : ℝ :=
  Real.log (1 + t) / Real.log 2 +
    ((1 + t) * (Real.log (1 + t) / Real.log 2) + (1 - t) * (Real.log (1 - t) / Real.log 2)) * (1 / 2)

lemma edgeFold_sound {iv : I} (hiv : IMem iv (Real.log 2)⁻¹) :
    ∀ (ts : List J) (fs : List (ℝ → ℝ)),
      List.Forall₂ JMem ts fs →
      (edgeFold iv ts).2.2 = true →
      (∀ f ∈ fs, ∀ b, IMem B_INT b → |f b| < 1) ∧
      JMem (edgeFold iv ts).1 (fun b => ((1 : ℝ) / 256) * (fs.map (fun f => 1 + f b)).prod) ∧
      JMem (edgeFold iv ts).2.1 (fun b => (16 : ℝ) - (fs.map (fun f => edgeTermR (f b))).sum) := by
  have haux : ∀ (accQ accE : J) (accOk : Bool) (p0 s0 : ℝ → ℝ),
      (accOk = true → JMem accQ p0 ∧ JMem accE s0) →
      ∀ (ts : List J) (fs : List (ℝ → ℝ)),
        List.Forall₂ JMem ts fs →
        let r := ts.foldl (fun acc t => edgeStep iv t acc) (accQ, accE, accOk)
        r.2.2 = true →
        (∀ f ∈ fs, ∀ b, IMem B_INT b → |f b| < 1) ∧
        JMem r.1 (fun b => p0 b * (fs.map (fun f => 1 + f b)).prod) ∧
        JMem r.2.1 (fun b => s0 b + (fs.map (fun f => edgeTermR (f b))).sum) := by
    intro accQ accE accOk p0 s0 hacc ts
    induction ts generalizing accQ accE accOk p0 s0 with
    | nil =>
      intro fs hfa r hok
      cases hfa
      dsimp only [r] at hok ⊢
      obtain ⟨hQ, hE⟩ := hacc hok
      exact ⟨fun _ hf => by simp at hf, by simpa using hQ, by simpa using hE⟩
    | cons t ts ih =>
      intro fs hfa r hok
      cases hfa with
      | cons ht hrest =>
        rename_i f fs'
        simp only [r, List.foldl_cons] at hok ⊢
        set st := edgeStep iv t (accQ, accE, accOk)
        have hstep : st.2.2 = true →
            accOk = true ∧
            (∀ b, IMem B_INT b → |f b| < 1) ∧
            JMem st.1 (fun b => p0 b * (1 + f b)) ∧
            JMem st.2.1 (fun b => s0 b + edgeTermR (f b)) := by
          intro hs; simp only [st, edgeStep] at hs ⊢
          split at hs
          · rename_i hz
            simp only [hz, ↓reduceIte] at hs ⊢
            rw [beq_iff_eq] at hz
            obtain ⟨hQ, hE⟩ := hacc hs
            have hf0 : ∀ b, IMem B_INT b → f b = 0 := by
              intro b hb; have hm := jVal_mem ht hb
              rw [hz] at hm
              have hzv : jVal B_INT jZero = iZero := by decide
              rw [hzv] at hm; simp only [IMem, iZero, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at hm; linarith
            refine ⟨hs, fun b hb => by rw [hf0 b hb]; simp,
              ?_, ?_⟩
            · obtain ⟨c, a, hc, ha, he⟩ := hQ
              exact ⟨c, a, hc, ha, fun b hb => let ⟨e, hm, eq⟩ := he b hb; ⟨e, hm, by dsimp only; rw [hf0 b hb, eq]; ring⟩⟩
            · obtain ⟨c, a, hc, ha, he⟩ := hE
              exact ⟨c, a, hc, ha, fun b hb => let ⟨e, hm, eq⟩ := he b hb
                ⟨e, hm, by simp [hf0 b hb, edgeTermR, eq]⟩⟩
          · rename_i hnz
            simp only [hnz, Bool.and_eq_true] at hs ⊢
            obtain ⟨hQ, hE⟩ := hacc hs.1.1
            have htp := jMem_add jMem_one ht
            have htm := jMem_sub' jMem_one ht
            obtain ⟨hp1, hlp⟩ := logj1_sound hiv htp hs.1.2
            obtain ⟨hm1, hlm⟩ := logj1_sound hiv htm hs.2
            refine ⟨hs.1.1, fun b hb => abs_lt.mpr ⟨by linarith [hp1 b hb], by linarith [hm1 b hb]⟩,
              jMem_mul hQ htp, jMem_add hE (jMem_add hlp (jMem_mulK (jMem_add (jMem_mul htp hlp) (jMem_mul htm hlm)) iMem_HALF))⟩
        have hrec := ih st.1 st.2.1 st.2.2 (fun b => p0 b * (1 + f b)) (fun b => s0 b + edgeTermR (f b))
          (fun hs => let r := hstep hs; ⟨r.2.2.1, r.2.2.2⟩) fs' hrest hok
        have hst_ok : st.2.2 = true := by
          have hfalse : ∀ (l : List J) (q e : J), (l.foldl (fun acc t => edgeStep iv t acc) (q, e, false)).2.2 = false := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons x xs ihx =>
              intro q e; simp only [List.foldl_cons, edgeStep]
              split
              · exact ihx q e
              · simp only [Bool.false_and]; exact ihx _ _
          cases h : st.2.2
          · rw [(Prod.ext rfl (Prod.ext rfl h) : st = (st.1, st.2.1, false))] at hok
            rw [hfalse] at hok; exact absurd hok (by decide)
          · rfl
        have hst := hstep hst_ok
        refine ⟨fun g hg => by rcases List.mem_cons.mp hg with rfl | hgr; exact hst.2.1; exact hrec.1 g hgr,
          ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons, ← mul_assoc]; exact hrec.2.1
        · simp only [List.map_cons, List.sum_cons, ← add_assoc]; exact hrec.2.2
  intro ts fs hfa hok
  have h := haux (jConst Q_INT) jZero true (fun _ => (1 : ℝ) / 256) (fun _ => 0)
    (fun _ => ⟨jMem_const iMem_Q, jMem_zero⟩) ts fs hfa hok
  refine ⟨h.1, h.2.1, ?_⟩
  have hsub := jMem_sub' (jMem_const (iMem_exact 16)) h.2.2
  unfold edgeFold; dsimp only
  simpa only [Int.cast_ofNat, zero_add] using hsub

lemma edgeEstar_eq_16_sub {x : Fin 9 → ℝ} (hx : ValidBias x) (i : Fin 9) :
    edgeEstar x i = 16 - ∑ j ∈ Finset.univ.erase i, edgeTermR (edgeSign i j * x j) := by
  unfold edgeEstar edgeQ binEnt2 edgeTermR
  have h1p : ∀ j : Fin 9, 0 < 1 + edgeSign i j * x j := fun j => by
    have := abs_lt.mp (hx j); unfold edgeSign; cases h : edgeBit i j <;> simp [boolSign] <;> linarith
  have h1m : ∀ j : Fin 9, 0 < 1 - edgeSign i j * x j := fun j => by
    have := abs_lt.mp (hx j); unfold edgeSign; cases h : edgeBit i j <;> simp [boolSign] <;> linarith
  have hbin : ∀ j ∈ Finset.univ.erase i,
      entH ((1 + x j) / 2) + entH (1 - (1 + x j) / 2) =
      1 - ((1 + edgeSign i j * x j) * (Real.log (1 + edgeSign i j * x j) / Real.log 2) +
           (1 - edgeSign i j * x j) * (Real.log (1 - edgeSign i j * x j) / Real.log 2)) * (1 / 2) := by
    intro j _
    set t := edgeSign i j * x j
    have hp := h1p j; have hm := h1m j
    have hsw : entH ((1 + x j) / 2) + entH (1 - (1 + x j) / 2) = entH ((1 + t) / 2) + entH ((1 - t) / 2) := by
      simp only [t, edgeSign]; cases h : edgeBit i j <;> simp [boolSign] <;> ring_nf
    rw [hsw]
    have hp2 : (1 + t) / 2 ≠ 0 := by linarith
    have hm2 : (1 - t) / 2 ≠ 0 := by linarith
    simp only [entH, hp2, hm2, ↓reduceIte]
    rw [Real.log_div hp.ne' (by norm_num), Real.log_div hm.ne' (by norm_num)]
    have hl := log2_ne; field_simp; simp only [t]; ring
  have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, (1 + edgeSign i j * x j) :=
    Finset.prod_pos (fun j _ => h1p j)
  rw [Real.log_mul (by norm_num) hprod_pos.ne',
      Real.log_prod (fun j _ => (h1p j).ne'),
      show (1 / 256 : ℝ) = ((2 : ℝ) ^ (8 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow,
      Finset.sum_congr rfl hbin, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_add_distrib, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : (-(8 * Real.log 2) + ∑ j ∈ Finset.univ.erase i, Real.log (1 + edgeSign i j * x j)) / Real.log 2 =
      -8 + ∑ j ∈ Finset.univ.erase i, Real.log (1 + edgeSign i j * x j) / Real.log 2 := by
    rw [add_div, Finset.sum_div, neg_div, mul_div_cancel_right₀ _ log2_ne]
  linarith

end C71a

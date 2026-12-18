module

public import C71a.PlainBound

@[expose] public section

namespace C71a


def SBITS : Nat := 96
def SCALE_N : Nat := 79228162514264337593543950336
def SCALE_M1 : Nat := 79228162514264337593543950335
def SCALE2_N : Nat := 6277101735386680763835789423207666416102355444464034512896
def SCALE : Int := Int.ofNat 79228162514264337593543950336
def SCALE2 : Int := Int.ofNat 6277101735386680763835789423207666416102355444464034512896
def SCALE_R : ℝ := (2 : ℝ) ^ (96 : Nat)

lemma scale_pos_i : (0 : Int) < SCALE := by decide
lemma scale_r_pos : (0 : ℝ) < SCALE_R := by norm_num [SCALE_R]
lemma scale_r_ne : SCALE_R ≠ 0 := scale_r_pos.ne'
lemma scale_n_cast : (SCALE_N : ℝ) = SCALE_R := by norm_num [SCALE_N, SCALE_R]
lemma scale_cast : (SCALE : ℝ) = SCALE_R := by norm_num [SCALE, SCALE_R]
lemma scale2_n_cast : (SCALE2_N : ℝ) = SCALE_R * SCALE_R := by norm_num [SCALE2_N, SCALE_R]
lemma scale2_cast : (SCALE2 : ℝ) = SCALE_R * SCALE_R := by norm_num [SCALE2, SCALE_R]

def negOfNat : Nat → Int
  | 0 => Int.ofNat 0
  | k + 1 => Int.negSucc k

private lemma negOfNat_eq (n : Nat) : negOfNat n = -(n : Int) := by
  cases n <;> simp [negOfNat]; omega

def cdiv (a b : Int) : Int := -((-a) / b)

lemma fdiv_le_div {a b : Int} (hb : (0 : Int) < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  have h : (a / b) * b ≤ a := by
    have := Int.mul_ediv_add_emod a b
    have hr := Int.emod_nonneg a hb.ne'
    have hc := Int.mul_comm (a / b) b
    omega
  exact_mod_cast h

lemma div_le_cdiv {a b : Int} (hb : (0 : Int) < b) :
    (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : Int) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have h : a ≤ -((-a) / b) * b := by
    have := Int.mul_ediv_add_emod (-a) b
    have hr := Int.emod_nonneg (-a) hb.ne'
    have hmul : -((-a) / b) * b = -(b * ((-a) / b)) := by ring
    omega
  unfold cdiv
  exact_mod_cast h

abbrev I := Int × Int

def IMem (x : I) (r : ℝ) : Prop :=
  (x.1 : ℝ) / SCALE_R ≤ r ∧ r ≤ (x.2 : ℝ) / SCALE_R

def iSub (x y : I) : Bool := decide (y.1 ≤ x.1 ∧ x.2 ≤ y.2)

lemma iSub_sound {x y : I} {r : ℝ} (h : iSub x y = true) (hx : IMem x r) : IMem y r := by
  simp only [iSub, decide_eq_true_eq] at h
  have h1 : (y.1 : ℝ) ≤ (x.1 : ℝ) := Int.cast_le.mpr h.1
  have h2 : (x.2 : ℝ) ≤ (y.2 : ℝ) := Int.cast_le.mpr h.2
  exact ⟨(div_le_div_of_nonneg_right h1 scale_r_pos.le).trans hx.1,
         hx.2.trans (div_le_div_of_nonneg_right h2 scale_r_pos.le)⟩

def iZero : I := (Int.ofNat 0, Int.ofNat 0)
def iOne : I := (SCALE, SCALE)
def iExact (n : Int) : I := (n * SCALE, n * SCALE)
def iNeg (x : I) : I := match x with | (a, b) => (Int.neg b, Int.neg a)
def iAdd (x y : I) : I :=
  match x, y with
  | (Int.ofNat 0, Int.ofNat 0), y => y
  | x, (Int.ofNat 0, Int.ofNat 0) => x
  | (a, b), (c, d) => (Int.add a c, Int.add b d)
def iSub' (x y : I) : I :=
  match x, y with
  | x, (Int.ofNat 0, Int.ofNat 0) => x
  | (Int.ofNat 0, Int.ofNat 0), (c, d) => (Int.neg d, Int.neg c)
  | (a, b), (c, d) => (Int.sub a d, Int.sub b c)
def iMin4 (a b c d : Int) : Int := min (min a b) (min c d)
def iMax4 (a b c d : Int) : Int := max (max a b) (max c d)
def iMulSlow (x y : I) : I :=
  let p1 := x.1 * y.1
  let p2 := x.1 * y.2
  let p3 := x.2 * y.1
  let p4 := x.2 * y.2
  (iMin4 p1 p2 p3 p4 / SCALE, cdiv (iMax4 p1 p2 p3 p4) SCALE)
def iMul (x y : I) : I :=
  match x, y with
  | (Int.ofNat 0, Int.ofNat 0), _ => iZero
  | _, (Int.ofNat 0, Int.ofNat 0) => iZero
  | (Int.ofNat a, Int.ofNat b), (Int.ofNat c, Int.ofNat d) =>
    (Int.ofNat (Nat.div (Nat.mul a c) SCALE_N),
     Int.ofNat (Nat.div (Nat.add (Nat.mul b d) SCALE_M1) SCALE_N))
  | (Int.negSucc a, Int.negSucc b), (Int.negSucc c, Int.negSucc d) =>
    (Int.ofNat (Nat.div (Nat.mul (Nat.add b 1) (Nat.add d 1)) SCALE_N),
     Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.add a 1) (Nat.add c 1)) SCALE_M1) SCALE_N))
  | (Int.ofNat a, Int.ofNat b), (Int.negSucc c, Int.negSucc d) =>
    (negOfNat (Nat.div (Nat.add (Nat.mul b (Nat.add c 1)) SCALE_M1) SCALE_N),
     negOfNat (Nat.div (Nat.mul a (Nat.add d 1)) SCALE_N))
  | (Int.negSucc a, Int.negSucc b), (Int.ofNat c, Int.ofNat d) =>
    (negOfNat (Nat.div (Nat.add (Nat.mul (Nat.add a 1) d) SCALE_M1) SCALE_N),
     negOfNat (Nat.div (Nat.mul (Nat.add b 1) c) SCALE_N))
  | _, _ => iMulSlow x y
def iMulI (x : I) (n : Int) : I :=
  match n with
  | Int.ofNat 0 => iZero
  | Int.ofNat 1 => x
  | Int.negSucc 0 => iNeg x
  | Int.ofNat k => (Int.mul x.1 (Int.ofNat k), Int.mul x.2 (Int.ofNat k))
  | Int.negSucc k => (Int.mul x.2 (Int.negSucc k), Int.mul x.1 (Int.negSucc k))
def iDivI (x : I) (n : Int) : I := (x.1 / n, cdiv x.2 n)
def iRat (p q : Int) : I := iDivI (iExact p) q
def iAbs (x : I) : I :=
  match x with
  | (Int.ofNat a, Int.ofNat b) => (Int.ofNat a, Int.ofNat b)
  | (Int.negSucc a, Int.negSucc b) => (Int.ofNat (Nat.add b 1), Int.ofNat (Nat.add a 1))
  | (a, b) => (max 0 (max a (-b)), max (-a) b)
def iSq (x : I) : I :=
  match x with
  | (Int.ofNat 0, Int.ofNat 0) => iZero
  | (Int.ofNat a, Int.ofNat b) =>
    (Int.ofNat (Nat.div (Nat.mul a a) SCALE_N),
     Int.ofNat (Nat.div (Nat.add (Nat.mul b b) SCALE_M1) SCALE_N))
  | (Int.negSucc a, Int.negSucc b) =>
    (Int.ofNat (Nat.div (Nat.mul (Nat.add b 1) (Nat.add b 1)) SCALE_N),
     Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.add a 1) (Nat.add a 1)) SCALE_M1) SCALE_N))
  | _ =>
    let a := iAbs x
    ((a.1 * a.1) / SCALE, cdiv (a.2 * a.2) SCALE)
def iInv (x : I) : I :=
  match x with
  | (Int.ofNat (a + 1), Int.ofNat b) =>
    (Int.ofNat (Nat.div SCALE2_N b),
     Int.ofNat (Nat.div (Nat.add SCALE2_N a) (Nat.add a 1)))
  | _ => (SCALE2 / x.2, cdiv SCALE2 x.1)
def iDiv (x y : I) : I := iMul x (iInv y)
def iHull (x y : I) : I := (min x.1 y.1, max x.2 y.2)

lemma iNeg_eq (x : I) : iNeg x = (-x.2, -x.1) := by cases x; rfl

lemma iAdd_eq (x y : I) : iAdd x y = (x.1 + y.1, x.2 + y.2) := by
  unfold iAdd; split
  · simp
  · simp
  · rfl

lemma iSub'_eq (x y : I) : iSub' x y = (x.1 - y.2, x.2 - y.1) := by
  unfold iSub'; split
  · simp
  · simp; exact ⟨rfl, rfl⟩
  · rfl

lemma iMul_zero_left (y : I) : iMul iZero y = iZero := rfl
lemma iMul_zero_right (x : I) : iMul x iZero = iZero := by
  rcases x with ⟨⟨_ | _⟩ | _, ⟨_ | _⟩ | _⟩ <;> rfl

lemma iMem_exact (n : Int) : IMem (iExact n) (n : ℝ) := by
  simp only [IMem, iExact, Int.cast_mul, scale_cast, mul_div_cancel_right₀ _ scale_r_ne, le_rfl, and_self]

lemma iMem_zero : IMem iZero 0 := by simpa [iZero, iExact] using iMem_exact 0
lemma iMem_one : IMem iOne 1 := by simpa [iOne, iExact] using iMem_exact 1

lemma iMem_neg {x : I} {r : ℝ} (hx : IMem x r) : IMem (iNeg x) (-r) := by
  rw [iNeg_eq]; simp only [IMem, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg hx.2, by linarith [hx.1]⟩

lemma iMem_add {x y : I} {r s : ℝ} (hx : IMem x r) (hy : IMem y s) : IMem (iAdd x y) (r + s) := by
  rw [iAdd_eq]; simp only [IMem, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

lemma iMem_sub {x y : I} {r s : ℝ} (hx : IMem x r) (hy : IMem y s) : IMem (iSub' x y) (r - s) := by
  rw [iSub'_eq]; simp only [IMem, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma fdiv_nat_scale (k : Nat) :
    ((Int.ofNat (Nat.div k SCALE_N) : Int) : ℝ) / SCALE_R ≤ (k : ℝ) / (SCALE_R * SCALE_R) := by
  have hS := scale_r_pos
  rw [div_le_div_iff₀ hS (mul_pos hS hS)]
  have hm : (Nat.div k SCALE_N : Nat) * SCALE_N ≤ k := Nat.div_mul_le_self k SCALE_N
  have hmr : (Nat.div k SCALE_N : ℝ) * SCALE_R ≤ (k : ℝ) := by rw [← scale_n_cast]; exact_mod_cast hm
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; nlinarith

private lemma cdiv_nat_scale (k : Nat) :
    (k : ℝ) / (SCALE_R * SCALE_R) ≤ ((Int.ofNat (Nat.div (Nat.add k SCALE_M1) SCALE_N) : Int) : ℝ) / SCALE_R := by
  have hS := scale_r_pos
  rw [div_le_div_iff₀ (mul_pos hS hS) hS]
  have hm : k ≤ Nat.div (Nat.add k SCALE_M1) SCALE_N * SCALE_N := by
    have h1 := Nat.div_add_mod (k + SCALE_M1) SCALE_N
    have h2 : (k + SCALE_M1) % SCALE_N ≤ SCALE_M1 := by
      have : (k + SCALE_M1) % SCALE_N < SCALE_N := Nat.mod_lt _ (by decide : 0 < SCALE_N)
      have : SCALE_M1 + 1 = SCALE_N := by decide
      omega
    have h3 : SCALE_N * ((k + SCALE_M1) / SCALE_N) = ((k + SCALE_M1) / SCALE_N) * SCALE_N := Nat.mul_comm _ _
    change k ≤ ((k + SCALE_M1) / SCALE_N) * SCALE_N; omega
  have hmr : (k : ℝ) ≤ (Nat.div (Nat.add k SCALE_M1) SCALE_N : ℝ) * SCALE_R := by
    rw [← scale_n_cast]; exact_mod_cast hm
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; nlinarith

private lemma iMem_mulSlow {x y : I} {r s : ℝ} (hx : IMem x r) (hy : IMem y s) : IMem (iMulSlow x y) (r * s) := by
  have hS := scale_r_pos
  have h1 : (x.1 : ℝ) ≤ r * SCALE_R ∧ r * SCALE_R ≤ (x.2 : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have h2 : (y.1 : ℝ) ≤ s * SCALE_R ∧ s * SCALE_R ≤ (y.2 : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  have hcorner : ∀ (u1 u2 u v1 v2 v : ℝ), u1 ≤ u → u ≤ u2 → v1 ≤ v → v ≤ v2 →
      min (min (u1 * v1) (u1 * v2)) (min (u2 * v1) (u2 * v2)) ≤ u * v ∧
      u * v ≤ max (max (u1 * v1) (u1 * v2)) (max (u2 * v1) (u2 * v2)) := by
    intro u1 u2 u v1 v2 v hu1 hu2 hv1 hv2
    constructor
    · rcases le_or_gt 0 u with hu | hu
      · have : u * v1 ≤ u * v := mul_le_mul_of_nonneg_left hv1 hu
        rcases le_or_gt 0 v1 with hv | hv
        · simp only [min_le_iff]; left; left; nlinarith
        · simp only [min_le_iff]; right; left; nlinarith
      · have : u * v2 ≤ u * v := mul_le_mul_of_nonpos_left hv2 hu.le
        rcases le_or_gt 0 v2 with hv | hv
        · simp only [min_le_iff]; left; right; nlinarith
        · simp only [min_le_iff]; right; right; nlinarith
    · rcases le_or_gt 0 u with hu | hu
      · rcases le_or_gt 0 v2 with hv | hv
        · simp only [le_max_iff]; right; right; nlinarith
        · simp only [le_max_iff]; left; right; nlinarith
      · rcases le_or_gt 0 v1 with hv | hv
        · simp only [le_max_iff]; right; left; nlinarith
        · simp only [le_max_iff]; left; left; nlinarith
  have hc := hcorner (x.1 : ℝ) (x.2 : ℝ) (r * SCALE_R) (y.1 : ℝ) (y.2 : ℝ) (s * SCALE_R) h1.1 h1.2 h2.1 h2.2
  have hlo : ((iMin4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2) : Int) : ℝ) ≤ (r * s) * (SCALE_R * SCALE_R) := by
    simp only [iMin4, Int.cast_min, Int.cast_mul]; linarith [hc.1]
  have hhi : (r * s) * (SCALE_R * SCALE_R) ≤ ((iMax4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2) : Int) : ℝ) := by
    simp only [iMax4, Int.cast_max, Int.cast_mul]; linarith [hc.2]
  have hf := fdiv_le_div (a := iMin4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2)) scale_pos_i
  have hg := div_le_cdiv (a := iMax4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2)) scale_pos_i
  rw [scale_cast] at hf hg
  constructor
  · exact (div_le_div_of_nonneg_right hf hS.le).trans (by rw [div_div, div_le_iff₀ (mul_pos hS hS)]; exact hlo)
  · exact (by rw [le_div_iff₀ (mul_pos hS hS)]; exact hhi :
      r * s ≤ ((iMax4 (x.1 * y.1) (x.1 * y.2) (x.2 * y.1) (x.2 * y.2) : Int) : ℝ) / (SCALE_R * SCALE_R)).trans
      (by rw [← div_div]; exact div_le_div_of_nonneg_right hg hS.le)

lemma iMem_mul {x y : I} {r s : ℝ} (hx : IMem x r) (hy : IMem y s) : IMem (iMul x y) (r * s) := by
  have hS := scale_r_pos; have hS2 := mul_pos hS hS
  unfold iMul; split
  · have hr : r = 0 := by
      have h1 := hx.1; have h2 := hx.2
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at h1 h2; linarith only [h1, h2]
    rw [hr, zero_mul]; exact iMem_zero
  · have hs : s = 0 := by
      have h1 := hy.1; have h2 := hy.2
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at h1 h2; linarith only [h1, h2]
    rw [hs, mul_zero]; exact iMem_zero
  · rename_i a b c d _ _
    have h1a : (a : ℝ) ≤ r * SCALE_R := by simpa [IMem] using (div_le_iff₀ hS).mp hx.1
    have h1b : r * SCALE_R ≤ (b : ℝ) := by simpa [IMem] using (le_div_iff₀ hS).mp hx.2
    have h2c : (c : ℝ) ≤ s * SCALE_R := by simpa [IMem] using (div_le_iff₀ hS).mp hy.1
    have h2d : s * SCALE_R ≤ (d : ℝ) := by simpa [IMem] using (le_div_iff₀ hS).mp hy.2
    have hlo : ((Nat.mul a c : Nat) : ℝ) ≤ (r * s) * (SCALE_R * SCALE_R) := by
      change ((a * c : Nat) : ℝ) ≤ _; push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c]
    have hhi : (r * s) * (SCALE_R * SCALE_R) ≤ ((Nat.mul b d : Nat) : ℝ) := by
      change _ ≤ ((b * d : Nat) : ℝ); push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c]
    exact ⟨(fdiv_nat_scale _).trans ((div_le_iff₀ hS2).mpr hlo), ((le_div_iff₀ hS2).mpr hhi).trans (cdiv_nat_scale _)⟩
  · rename_i a b c d
    have h1a : -((a : ℝ) + 1) ≤ r * SCALE_R := by simpa [IMem, Int.cast_negSucc] using (div_le_iff₀ hS).mp hx.1
    have h1b : r * SCALE_R ≤ -((b : ℝ) + 1) := by simpa [IMem, Int.cast_negSucc] using (le_div_iff₀ hS).mp hx.2
    have h2c : -((c : ℝ) + 1) ≤ s * SCALE_R := by simpa [IMem, Int.cast_negSucc] using (div_le_iff₀ hS).mp hy.1
    have h2d : s * SCALE_R ≤ -((d : ℝ) + 1) := by simpa [IMem, Int.cast_negSucc] using (le_div_iff₀ hS).mp hy.2
    have hlo : ((Nat.mul (Nat.add b 1) (Nat.add d 1) : Nat) : ℝ) ≤ (r * s) * (SCALE_R * SCALE_R) := by
      change (((b + 1) * (d + 1) : Nat) : ℝ) ≤ _; push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) d]
    have hhi : (r * s) * (SCALE_R * SCALE_R) ≤ ((Nat.mul (Nat.add a 1) (Nat.add c 1) : Nat) : ℝ) := by
      change _ ≤ (((a + 1) * (c + 1) : Nat) : ℝ); push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) d]
    exact ⟨(fdiv_nat_scale _).trans ((div_le_iff₀ hS2).mpr hlo), ((le_div_iff₀ hS2).mpr hhi).trans (cdiv_nat_scale _)⟩
  · rename_i a b c d _
    have h1a : (a : ℝ) ≤ r * SCALE_R := by simpa [IMem] using (div_le_iff₀ hS).mp hx.1
    have h1b : r * SCALE_R ≤ (b : ℝ) := by simpa [IMem] using (le_div_iff₀ hS).mp hx.2
    have h2c : -((c : ℝ) + 1) ≤ s * SCALE_R := by simpa [IMem, Int.cast_negSucc] using (div_le_iff₀ hS).mp hy.1
    have h2d : s * SCALE_R ≤ -((d : ℝ) + 1) := by simpa [IMem, Int.cast_negSucc] using (le_div_iff₀ hS).mp hy.2
    have hlo : -((Nat.mul b (Nat.add c 1) : Nat) : ℝ) / (SCALE_R * SCALE_R) ≤ r * s := by
      rw [div_le_iff₀ hS2]; change -((b * (c + 1) : Nat) : ℝ) ≤ _; push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
    have hhi : r * s ≤ -((Nat.mul a (Nat.add d 1) : Nat) : ℝ) / (SCALE_R * SCALE_R) := by
      rw [le_div_iff₀ hS2]; change _ ≤ -((a * (d + 1) : Nat) : ℝ); push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) d]
    simp only [IMem, negOfNat_eq, Int.cast_neg, Int.cast_natCast, neg_div] at hlo hhi ⊢
    have fc := cdiv_nat_scale (Nat.mul b (Nat.add c 1)); simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at fc
    have ff := fdiv_nat_scale (Nat.mul a (Nat.add d 1)); simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ff
    exact ⟨(neg_le_neg fc).trans hlo, hhi.trans (neg_le_neg ff)⟩
  · rename_i a b c d _
    have h1a : -((a : ℝ) + 1) ≤ r * SCALE_R := by simpa [IMem, Int.cast_negSucc] using (div_le_iff₀ hS).mp hx.1
    have h1b : r * SCALE_R ≤ -((b : ℝ) + 1) := by simpa [IMem, Int.cast_negSucc] using (le_div_iff₀ hS).mp hx.2
    have h2c : (c : ℝ) ≤ s * SCALE_R := by simpa [IMem] using (div_le_iff₀ hS).mp hy.1
    have h2d : s * SCALE_R ≤ (d : ℝ) := by simpa [IMem] using (le_div_iff₀ hS).mp hy.2
    have hlo : -((Nat.mul (Nat.add a 1) d : Nat) : ℝ) / (SCALE_R * SCALE_R) ≤ r * s := by
      rw [div_le_iff₀ hS2]; change -(((a + 1) * d : Nat) : ℝ) ≤ _; push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c]
    have hhi : r * s ≤ -((Nat.mul (Nat.add b 1) c : Nat) : ℝ) / (SCALE_R * SCALE_R) := by
      rw [le_div_iff₀ hS2]; change _ ≤ -(((b + 1) * c : Nat) : ℝ); push_cast
      nlinarith only [h1a, h1b, h2c, h2d, Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) c]
    simp only [IMem, negOfNat_eq, Int.cast_neg, Int.cast_natCast, neg_div] at hlo hhi ⊢
    have fc := cdiv_nat_scale (Nat.mul (Nat.add a 1) d); simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at fc
    have ff := fdiv_nat_scale (Nat.mul (Nat.add b 1) c); simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ff
    exact ⟨(neg_le_neg fc).trans hlo, hhi.trans (neg_le_neg ff)⟩
  · exact iMem_mulSlow hx hy

lemma iMem_mulI {x : I} {r : ℝ} (hx : IMem x r) (n : Int) : IMem (iMulI x n) (r * (n : ℝ)) := by
  have hge : ∀ k : Nat, IMem (x.1 * (k : Int), x.2 * (k : Int)) (r * ((k : Int) : ℝ)) := fun k => by
    have hk : (0 : ℝ) ≤ ((k : Int) : ℝ) := by rw [Int.cast_natCast]; exact Nat.cast_nonneg k
    simp only [IMem, Int.cast_mul, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonneg_right hx.1 hk, mul_le_mul_of_nonneg_right hx.2 hk⟩
  have hlt : ∀ k : Nat, IMem (x.2 * Int.negSucc k, x.1 * Int.negSucc k) (r * (Int.negSucc k : ℝ)) := fun k => by
    have hk : (Int.negSucc k : ℝ) ≤ 0 := Int.cast_nonpos.mpr (by omega)
    simp only [IMem, Int.cast_mul, mul_div_right_comm]
    exact ⟨mul_le_mul_of_nonpos_right hx.2 hk, mul_le_mul_of_nonpos_right hx.1 hk⟩
  match n with
  | Int.ofNat 0 =>
    change IMem iZero (r * ((0 : Int) : ℝ)); rw [Int.cast_zero, mul_zero]; exact iMem_zero
  | Int.ofNat 1 =>
    change IMem x (r * ((1 : Int) : ℝ)); rw [Int.cast_one, mul_one]; exact hx
  | Int.negSucc 0 =>
    change IMem (iNeg x) (r * ((-1 : Int) : ℝ)); rw [Int.cast_neg, Int.cast_one, mul_neg_one]; exact iMem_neg hx
  | Int.ofNat (k + 2) => exact hge (k + 2)
  | Int.negSucc (k + 1) => exact hlt (k + 1)

lemma iMem_divI {x : I} {r : ℝ} {n : Int} (hx : IMem x r) (hn : 0 < n) :
    IMem (iDivI x n) (r / (n : ℝ)) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  have hS := scale_r_pos
  have hf := fdiv_le_div (a := x.1) hn
  have hg := div_le_cdiv (a := x.2) hn
  constructor
  · calc ((x.1 / n : Int) : ℝ) / SCALE_R ≤ ((x.1 : ℝ) / (n : ℝ)) / SCALE_R := div_le_div_of_nonneg_right hf hS.le
      _ = ((x.1 : ℝ) / SCALE_R) / (n : ℝ) := by rw [div_right_comm]
      _ ≤ r / (n : ℝ) := div_le_div_of_nonneg_right hx.1 hn'.le
  · calc r / (n : ℝ) ≤ ((x.2 : ℝ) / SCALE_R) / (n : ℝ) := div_le_div_of_nonneg_right hx.2 hn'.le
      _ = ((x.2 : ℝ) / (n : ℝ)) / SCALE_R := by rw [div_right_comm]
      _ ≤ ((cdiv x.2 n : Int) : ℝ) / SCALE_R := div_le_div_of_nonneg_right hg hS.le

lemma iMem_rat (p : Int) {q : Int} (hq : 0 < q) : IMem (iRat p q) ((p : ℝ) / (q : ℝ)) :=
  iMem_divI (iMem_exact p) hq

lemma iAbs_eq {x : I} (hle : x.1 ≤ x.2) : iAbs x = (max 0 (max x.1 (-x.2)), max (-x.1) x.2) := by
  rcases x with ⟨a, b⟩
  match a, b with
  | Int.ofNat a, Int.ofNat b => simp only [iAbs, Prod.mk.injEq, Int.ofNat_eq_natCast]; constructor <;> omega
  | Int.negSucc a, Int.negSucc b =>
    dsimp only at hle
    simp only [iAbs, Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Prod.mk.injEq, Nat.cast_add, Nat.cast_one] at hle ⊢
    constructor <;> omega
  | Int.ofNat _, Int.negSucc _ | Int.negSucc _, Int.ofNat _ => rfl

lemma iMem_abs {x : I} {r : ℝ} (hx : IMem x r) : IMem (iAbs x) |r| := by
  have hS := scale_r_pos
  have hle : x.1 ≤ x.2 := by
    have : (x.1 : ℝ) ≤ (x.2 : ℝ) := ((div_le_iff₀ hS).mp hx.1).trans ((le_div_iff₀ hS).mp hx.2)
    exact_mod_cast this
  rw [iAbs_eq hle]
  simp only [IMem, Int.cast_max, Int.cast_zero, Int.cast_neg]
  constructor
  · rw [div_le_iff₀ hS]; simp only [max_le_iff]
    have h1 := (div_le_iff₀ hS).mp hx.1
    have h2 := (le_div_iff₀ hS).mp hx.2
    exact ⟨mul_nonneg (abs_nonneg r) hS.le,
      ⟨h1.trans (mul_le_mul_of_nonneg_right (le_abs_self r) hS.le),
       by nlinarith [neg_le_abs r]⟩⟩
  · rw [le_div_iff₀ hS]; simp only [le_max_iff]
    have h1 := (div_le_iff₀ hS).mp hx.1
    have h2 := (le_div_iff₀ hS).mp hx.2
    rcases le_or_gt 0 r with hr | hr
    · right; rw [abs_of_nonneg hr]; exact h2
    · left; rw [abs_of_neg hr]; linarith

lemma iMem_sq {x : I} {r : ℝ} (hx : IMem x r) : IMem (iSq x) (r ^ 2) := by
  have hS := scale_r_pos; have hS2 := mul_pos hS hS
  have hle : x.1 ≤ x.2 := by
    have : (x.1 : ℝ) ≤ (x.2 : ℝ) := ((div_le_iff₀ hS).mp hx.1).trans ((le_div_iff₀ hS).mp hx.2)
    exact_mod_cast this
  unfold iSq; split
  · have hr : r = 0 := by
      have h1 := hx.1; have h2 := hx.2
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at h1 h2; linarith only [h1, h2]
    rw [hr, zero_pow (by omega)]; exact iMem_zero
  · rename_i a b _
    have h1a : (a : ℝ) ≤ r * SCALE_R := by simpa [IMem] using (div_le_iff₀ hS).mp hx.1
    have h1b : r * SCALE_R ≤ (b : ℝ) := by simpa [IMem] using (le_div_iff₀ hS).mp hx.2
    have hlo : ((Nat.mul a a : Nat) : ℝ) ≤ r ^ 2 * (SCALE_R * SCALE_R) := by
      change ((a * a : Nat) : ℝ) ≤ _; push_cast
      nlinarith only [h1a, h1b, Nat.cast_nonneg (α := ℝ) a]
    have hhi : r ^ 2 * (SCALE_R * SCALE_R) ≤ ((Nat.mul b b : Nat) : ℝ) := by
      change _ ≤ ((b * b : Nat) : ℝ); push_cast
      nlinarith only [h1a, h1b, Nat.cast_nonneg (α := ℝ) a]
    exact ⟨(fdiv_nat_scale _).trans ((div_le_iff₀ hS2).mpr hlo), ((le_div_iff₀ hS2).mpr hhi).trans (cdiv_nat_scale _)⟩
  · rename_i a b
    have h1a : -((a : ℝ) + 1) ≤ r * SCALE_R := by simpa [IMem, Int.cast_negSucc] using (div_le_iff₀ hS).mp hx.1
    have h1b : r * SCALE_R ≤ -((b : ℝ) + 1) := by simpa [IMem, Int.cast_negSucc] using (le_div_iff₀ hS).mp hx.2
    have hlo : ((Nat.mul (Nat.add b 1) (Nat.add b 1) : Nat) : ℝ) ≤ r ^ 2 * (SCALE_R * SCALE_R) := by
      change (((b + 1) * (b + 1) : Nat) : ℝ) ≤ _; push_cast
      nlinarith only [h1a, h1b, Nat.cast_nonneg (α := ℝ) b]
    have hhi : r ^ 2 * (SCALE_R * SCALE_R) ≤ ((Nat.mul (Nat.add a 1) (Nat.add a 1) : Nat) : ℝ) := by
      change _ ≤ (((a + 1) * (a + 1) : Nat) : ℝ); push_cast
      nlinarith only [h1a, h1b, Nat.cast_nonneg (α := ℝ) b]
    exact ⟨(fdiv_nat_scale _).trans ((div_le_iff₀ hS2).mpr hlo), ((le_div_iff₀ hS2).mpr hhi).trans (cdiv_nat_scale _)⟩
  · have ha := iMem_abs hx
    have h0 : (0 : ℝ) ≤ ((iAbs x).1 : ℝ) := by
      rw [iAbs_eq hle]; exact_mod_cast (le_max_left 0 _ : (0 : Int) ≤ _)
    have ha1 := (div_le_iff₀ hS).mp ha.1
    have ha2 := (le_div_iff₀ hS).mp ha.2
    have hf := fdiv_le_div (a := (iAbs x).1 * (iAbs x).1) scale_pos_i
    have hg := div_le_cdiv (a := (iAbs x).2 * (iAbs x).2) scale_pos_i
    rw [scale_cast] at hf hg
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    constructor
    · exact (div_le_div_of_nonneg_right hf hS.le).trans (by
        rw [div_div, div_le_iff₀ hS2]; push_cast; nlinarith only [ha1, h0, hsq])
    · exact (by rw [le_div_iff₀ hS2]; push_cast; nlinarith only [ha1, ha2, h0, hsq] :
        r ^ 2 ≤ ((iAbs x).2 * (iAbs x).2 : Int) / (SCALE_R * SCALE_R)).trans
        (by rw [← div_div]; exact div_le_div_of_nonneg_right hg hS.le)

lemma iMem_inv {x : I} {r : ℝ} (hx : IMem x r) (hpos : 0 < x.1) : IMem (iInv x) r⁻¹ := by
  have heq : iInv x = (SCALE2 / x.2, cdiv SCALE2 x.1) := by
    match x with
    | (Int.ofNat (a + 1), Int.ofNat b) =>
      set N := 6277101735386680763835789423207666416102355444464034512896
      refine Prod.ext rfl ?_
      change (((N + a) / (a + 1) : Nat) : Int) = -((-(N : Int)) / ((a + 1 : Nat) : Int))
      have h1 := Nat.div_add_mod (N + a) (a + 1)
      have h2 : (N + a) % (a + 1) ≤ a := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos a))
      have hap : (0 : Int) < ((a + 1 : Nat) : Int) := by omega
      have h3 := Int.mul_ediv_add_emod (-(N : Int)) ((a + 1 : Nat) : Int)
      have h4 := Int.emod_nonneg (-(N : Int)) hap.ne'
      have h5 := Int.emod_lt_of_pos (-(N : Int)) hap
      have h1i : ((a + 1 : Nat) : Int) * (((N + a) / (a + 1) : Nat) : Int) +
          (((N + a) % (a + 1) : Nat) : Int) = (N : Int) + (a : Int) := by exact_mod_cast h1
      have h2i : (((N + a) % (a + 1) : Nat) : Int) ≤ (a : Int) := by exact_mod_cast h2
      have h0i : (0 : Int) ≤ (((N + a) % (a + 1) : Nat) : Int) := Int.natCast_nonneg _
      have ha1 : ((a + 1 : Nat) : Int) = (a : Int) + 1 := Nat.cast_succ a
      nlinarith only [h1i, h2i, h0i, h3, h4, h5, ha1, hap]
    | (Int.ofNat 0, _) | (Int.negSucc _, _) | (Int.ofNat (_ + 1), Int.negSucc _) => rfl
  rw [heq]
  have hS := scale_r_pos
  have h1p : (0 : ℝ) < (x.1 : ℝ) := Int.cast_pos.mpr hpos
  have h1 := (div_le_iff₀ hS).mp hx.1
  have h2 := (le_div_iff₀ hS).mp hx.2
  have hrp : 0 < r := lt_of_lt_of_le (div_pos h1p hS) hx.1
  have h2p : 0 < x.2 := Int.cast_pos.mp (lt_of_lt_of_le h1p (h1.trans h2))
  have hf := fdiv_le_div (a := SCALE2) h2p
  have hg := div_le_cdiv (a := SCALE2) hpos
  rw [scale2_cast] at hf hg
  constructor
  · exact (div_le_div_of_nonneg_right hf hS.le).trans (by
      rw [div_right_comm, mul_div_cancel_right₀ _ hS.ne', div_le_iff₀ (Int.cast_pos.mpr h2p)]
      have : r⁻¹ * (r * SCALE_R) = SCALE_R := by field_simp
      nlinarith [inv_nonneg.mpr hrp.le])
  · exact (by
      rw [div_right_comm, mul_div_cancel_right₀ _ hS.ne', le_div_iff₀ h1p]
      have : r⁻¹ * (r * SCALE_R) = SCALE_R := by field_simp
      nlinarith [inv_nonneg.mpr hrp.le] : r⁻¹ ≤ ((SCALE_R * SCALE_R) / (x.1 : ℝ)) / SCALE_R).trans
      (div_le_div_of_nonneg_right hg hS.le)

lemma iMem_div {x y : I} {r s : ℝ} (hx : IMem x r) (hy : IMem y s) (hpos : 0 < y.1) :
    IMem (iDiv x y) (r / s) := by
  rw [div_eq_mul_inv]; exact iMem_mul hx (iMem_inv hy hpos)

lemma iMem_hull_left {x y : I} {r : ℝ} (hx : IMem x r) : IMem (iHull x y) r :=
  iSub_sound (by simp [iSub, iHull]) hx

lemma iMem_hull_right {x y : I} {r : ℝ} (hy : IMem y r) : IMem (iHull x y) r :=
  iSub_sound (by simp [iSub, iHull]) hy

def lnUnitLoop (u2 v2 : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, w => w
  | k + 1, j, x, w =>
    let w' := w + (2 * x) / ((2 * j + 1 : Nat) : Int)
    let x' := (x * u2) / v2
    lnUnitLoop u2 v2 k (j + 1) x' w'

def lnUnit (a b : Int) (terms : Nat) (tail : Int) : I :=
  let u := a - b
  let v := a + b
  let x0 := (SCALE * u) / v
  let w := lnUnitLoop (u * u) (v * v) terms 0 x0 0
  (w, w + 4 * (terms : Int) + tail)

private lemma lnUnitLoop_spec {u2 v2 : Int} {s : ℝ} (hu2 : 0 ≤ u2) (hv2 : 0 < v2)
    (hs_sq : (u2 : ℝ) / (v2 : ℝ) ≤ 1 / 9) (hs_eq : s ^ 2 = (u2 : ℝ) / (v2 : ℝ))
    (hs0 : 0 ≤ s) :
    ∀ (k j : Nat) (x : Int) (w : Int) (M_r : ℝ),
      0 ≤ M_r →
      M_r * s ^ (2 * j) - (9 : ℝ) / 8 ≤ (x : ℝ) →
      (x : ℝ) ≤ M_r * s ^ (2 * j) →
      (w : ℝ) + ∑ i ∈ Finset.range k, (2 * M_r * s ^ (2 * (j + i))) / (2 * (j + i : Nat) + 1 : ℝ) -
        4 * (k : ℝ) ≤ (lnUnitLoop u2 v2 k j x w : ℝ) ∧
      (lnUnitLoop u2 v2 k j x w : ℝ) ≤
        (w : ℝ) + ∑ i ∈ Finset.range k, (2 * M_r * s ^ (2 * (j + i))) / (2 * (j + i : Nat) + 1 : ℝ)
  | 0, _, _, w, _, _, _, _ => by simp [lnUnitLoop]
  | k + 1, j, x, w, M_r, hMr, hx_lo, hx_hi => by
    simp only [lnUnitLoop, Finset.sum_range_succ']
    let d : Int := (2 * j + 1 : Nat)
    have hd : 0 < d := by simp [d]
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by simp [d]
    have hw_lo : (2 * (x : ℝ)) / (d : ℝ) - 1 ≤ (((2 * x) / d : Int) : ℝ) := by
      have h := Int.mul_ediv_add_emod (2 * x) d
      have hr := Int.emod_lt_of_pos (2 * x) hd
      have hc := Int.mul_comm ((2 * x) / d) d
      have hi : 2 * x - d < ((2 * x) / d) * d := by omega
      have hdp : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
      rw [sub_le_iff_le_add, div_le_iff₀ hdp]
      have : ((2 * x - d : Int) : ℝ) < (((2 * x) / d * d : Int) : ℝ) := Int.cast_lt.mpr hi
      push_cast at this; linarith
    have hw_hi : (((2 * x) / d : Int) : ℝ) ≤ (2 * (x : ℝ)) / (d : ℝ) := by
      simpa using fdiv_le_div (a := 2 * x) hd
    have hx'_hi : (((x * u2) / v2 : Int) : ℝ) ≤ M_r * s ^ (2 * (j + 1)) := by
      have hf := fdiv_le_div (a := x * u2) hv2
      have hpow : s ^ (2 * (j + 1)) = s ^ (2 * j) * s ^ 2 := by rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
      rw [hpow, hs_eq]
      have hu' : (0 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu2
      have hv' : (0 : ℝ) < (v2 : ℝ) := Int.cast_pos.mpr hv2
      have hfc : (((x * u2) / v2 : Int) : ℝ) ≤ (x : ℝ) * ((u2 : ℝ) / (v2 : ℝ)) := by
        push_cast at hf; rwa [← mul_div_assoc]
      calc (((x * u2) / v2 : Int) : ℝ) ≤ (x : ℝ) * ((u2 : ℝ) / (v2 : ℝ)) := hfc
        _ ≤ (M_r * s ^ (2 * j)) * ((u2 : ℝ) / (v2 : ℝ)) := mul_le_mul_of_nonneg_right hx_hi (div_nonneg hu' hv'.le)
        _ = M_r * (s ^ (2 * j) * ((u2 : ℝ) / (v2 : ℝ))) := by ring
    have hx'_lo : M_r * s ^ (2 * (j + 1)) - (9 : ℝ) / 8 ≤ (((x * u2) / v2 : Int) : ℝ) := by
      have h := Int.mul_ediv_add_emod (x * u2) v2
      have hr := Int.emod_lt_of_pos (x * u2) hv2
      have hc := Int.mul_comm ((x * u2) / v2) v2
      have hi : x * u2 - v2 < ((x * u2) / v2) * v2 := by omega
      have hv' : (0 : ℝ) < (v2 : ℝ) := Int.cast_pos.mpr hv2
      have hu' : (0 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu2
      have h1 : (x : ℝ) * ((u2 : ℝ) / (v2 : ℝ)) - 1 ≤ (((x * u2) / v2 : Int) : ℝ) := by
        rw [sub_le_iff_le_add, le_iff_lt_or_eq]
        left
        have : ((x * u2 - v2 : Int) : ℝ) < (((x * u2) / v2 * v2 : Int) : ℝ) := Int.cast_lt.mpr hi
        push_cast at this
        have : (x : ℝ) * ((u2 : ℝ) / (v2 : ℝ)) = (x : ℝ) * (u2 : ℝ) / (v2 : ℝ) := by ring
        rw [this, div_lt_iff₀ hv']; linarith
      have h2 : (M_r * s ^ (2 * j) - (9 : ℝ) / 8) * ((u2 : ℝ) / (v2 : ℝ)) ≤
          (x : ℝ) * ((u2 : ℝ) / (v2 : ℝ)) := mul_le_mul_of_nonneg_right hx_lo (div_nonneg hu' hv'.le)
      have hpow : s ^ (2 * (j + 1)) = s ^ (2 * j) * s ^ 2 := by rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
      rw [hpow, hs_eq]
      nlinarith
    have ih := lnUnitLoop_spec hu2 hv2 hs_sq hs_eq hs0 k (j + 1) ((x * u2) / v2) (w + (2 * x) / d) M_r hMr hx'_lo hx'_hi
    have hidx : ∀ i : Nat, (2 * M_r * s ^ (2 * (j + (i + 1)))) / (2 * ((j + (i + 1) : Nat) : ℝ) + 1) =
        (2 * M_r * s ^ (2 * (j + 1 + i))) / (2 * ((j + 1 + i : Nat) : ℝ) + 1) := by
      intro i; rw [show j + (i + 1) = j + 1 + i by omega]
    rw [Finset.sum_congr rfl (fun i _ => hidx i)]
    have hterm_lo : (2 * M_r * s ^ (2 * (j + 0))) / (d : ℝ) - 4 ≤ (((2 * x) / d : Int) : ℝ) := by
      have h1 : 2 * (M_r * s ^ (2 * j) - (9 : ℝ) / 8) / (d : ℝ) ≤ 2 * (x : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h2 : (9 : ℝ) / 4 / (d : ℝ) ≤ (9 : ℝ) / 4 := div_le_self (by norm_num) hd'
      simp only [Nat.add_zero]
      have h3 : 2 * (M_r * s ^ (2 * j) - (9 : ℝ) / 8) / (d : ℝ) =
          2 * M_r * s ^ (2 * j) / (d : ℝ) - (9 : ℝ) / 4 / (d : ℝ) := by ring
      linarith
    have hterm_hi : (((2 * x) / d : Int) : ℝ) ≤ (2 * M_r * s ^ (2 * (j + 0))) / (d : ℝ) := by
      simp only [Nat.add_zero]
      exact hw_hi.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))
    constructor
    · simp only [Nat.add_zero, d] at hterm_lo ih ⊢; push_cast at hterm_lo ih ⊢
      linarith [ih.1]
    · simp only [Nat.add_zero, d] at hterm_hi ih ⊢; push_cast at hterm_hi ih ⊢
      linarith [ih.2]

lemma iMem_lnUnit {a b : Int} {terms : Nat} {tail : Int}
    (hb : 0 < b) (hba : b ≤ a) (hab : a ≤ 2 * b)
    (htail : 9 * SCALE ≤ 4 * ((2 * terms + 1 : Nat) : Int) * (3 : Int) ^ (2 * terms + 1) * tail) :
    IMem (lnUnit a b terms tail) (Real.log ((a : ℝ) / (b : ℝ))) := by
  let u : Int := a - b
  let v : Int := a + b
  have hu0 : 0 ≤ u := by omega
  have hv0 : 0 < v := by omega
  have h3u : 3 * u ≤ v := by omega
  let s : ℝ := (u : ℝ) / (v : ℝ)
  have hs0 : 0 ≤ s := div_nonneg (by exact_mod_cast hu0) (Int.cast_pos.mpr hv0).le
  have hs13 : s ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (Int.cast_pos.mpr hv0) (by norm_num)]
    have : (u : ℝ) * 3 ≤ (v : ℝ) := by exact_mod_cast (show u * 3 ≤ v by omega)
    linarith
  have hs_sq : ((u * u : Int) : ℝ) / ((v * v : Int) : ℝ) ≤ 1 / 9 := by
    push_cast; rw [show (u : ℝ) * u / ((v : ℝ) * v) = s ^ 2 by simp [s]; ring]; nlinarith
  have hs_eq : s ^ 2 = ((u * u : Int) : ℝ) / ((v * v : Int) : ℝ) := by simp [s]; ring
  have hx0_hi : (((SCALE * u) / v : Int) : ℝ) ≤ (SCALE_R * s) * s ^ (2 * 0) := by
    have hf := fdiv_le_div (a := SCALE * u) hv0
    push_cast [scale_cast] at hf
    rw [show (SCALE_R * s) * s ^ (2 * 0) = SCALE_R * (u : ℝ) / (v : ℝ) by simp [s]; ring]
    exact hf
  have hx0_lo : (SCALE_R * s) * s ^ (2 * 0) - (9 : ℝ) / 8 ≤ (((SCALE * u) / v : Int) : ℝ) := by
    have h := Int.mul_ediv_add_emod (SCALE * u) v
    have hr := Int.emod_lt_of_pos (SCALE * u) hv0
    have hc := Int.mul_comm ((SCALE * u) / v) v
    have hi : SCALE * u - v < ((SCALE * u) / v) * v := by omega
    have hv' : (0 : ℝ) < (v : ℝ) := Int.cast_pos.mpr hv0
    have h1 : ((SCALE * u - v : Int) : ℝ) < (((SCALE * u) / v * v : Int) : ℝ) := Int.cast_lt.mpr hi
    push_cast [scale_cast] at h1
    have hlt : SCALE_R * (u : ℝ) / (v : ℝ) - 1 < (((SCALE * u) / v : Int) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hv']; linarith
    rw [show (SCALE_R * s) * s ^ (2 * 0) = SCALE_R * (u : ℝ) / (v : ℝ) by simp [s]; ring]
    linarith
  have hloop := lnUnitLoop_spec (mul_nonneg hu0 hu0) (mul_pos hv0 hv0) hs_sq hs_eq hs0
    terms 0 ((SCALE * u) / v) 0 (SCALE_R * s) (mul_nonneg scale_r_pos.le hs0) hx0_lo hx0_hi
  have hser := log_one_add_div_one_sub_bounds hs0 (by linarith) terms
  have hrat : (1 + s) / (1 - s) = (a : ℝ) / (b : ℝ) := by
    have hvp : (v : ℝ) ≠ 0 := (Int.cast_pos.mpr hv0).ne'
    have hbp : (b : ℝ) ≠ 0 := (Int.cast_pos.mpr hb).ne'
    have h1p : 1 + s = 2 * (a : ℝ) / (v : ℝ) := by simp only [s, u, v] at hvp ⊢; push_cast at hvp ⊢; field_simp; ring
    have h1m : 1 - s = 2 * (b : ℝ) / (v : ℝ) := by simp only [s, u, v] at hvp ⊢; push_cast at hvp ⊢; field_simp; ring
    rw [h1p, h1m]; field_simp
  rw [hrat] at hser
  have hsum_eq : ∑ i ∈ Finset.range terms, (2 * (SCALE_R * s) * s ^ (2 * (0 + i))) / (2 * (0 + i : Nat) + 1 : ℝ) =
      SCALE_R * ∑ i ∈ Finset.range terms, (2 * s ^ (2 * i + 1)) / (2 * (i : ℝ) + 1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    simp only [zero_add, pow_succ]; ring
  have htail_r : SCALE_R * ((2 * s ^ (2 * terms + 1)) / ((2 * (terms : ℝ) + 1) * (1 - s ^ 2))) ≤ (tail : ℝ) := by
    have hsp : s ^ (2 * terms + 1) ≤ (1 / 3 : ℝ) ^ (2 * terms + 1) := pow_le_pow_left₀ hs0 hs13 _
    have h1s : (8 : ℝ) / 9 ≤ 1 - s ^ 2 := by nlinarith
    have hden : 0 < (2 * (terms : ℝ) + 1) * (8 / 9) := by positivity
    have h1 : (2 * s ^ (2 * terms + 1)) / ((2 * (terms : ℝ) + 1) * (1 - s ^ 2)) ≤
        (2 * (1 / 3 : ℝ) ^ (2 * terms + 1)) / ((2 * (terms : ℝ) + 1) * (8 / 9)) :=
      div_le_div₀ (by positivity) (by linarith) hden (mul_le_mul_of_nonneg_left h1s (by positivity))
    have htr : (9 : ℝ) * SCALE_R ≤ 4 * (2 * (terms : ℝ) + 1) * (3 : ℝ) ^ (2 * terms + 1) * (tail : ℝ) := by
      have : ((9 * SCALE : Int) : ℝ) ≤ ((4 * ((2 * terms + 1 : Nat) : Int) * (3 : Int) ^ (2 * terms + 1) * tail : Int) : ℝ) :=
        Int.cast_le.mpr htail
      push_cast [scale_cast] at this; exact this
    have h2 : SCALE_R * ((2 * (1 / 3 : ℝ) ^ (2 * terms + 1)) / ((2 * (terms : ℝ) + 1) * (8 / 9))) ≤ (tail : ℝ) := by
      rw [one_div, inv_pow, ← mul_div_assoc, div_le_iff₀ hden]
      have h3p : (0 : ℝ) < (3 : ℝ) ^ (2 * terms + 1) := by positivity
      have heq : SCALE_R * (2 * ((3 : ℝ) ^ (2 * terms + 1))⁻¹) * (4 * (3 : ℝ) ^ (2 * terms + 1) * (9 / 8)) =
          9 * SCALE_R := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_right htr (inv_nonneg.mpr h3p.le)]
    exact (mul_le_mul_of_nonneg_left h1 scale_r_pos.le).trans h2
  simp only [IMem, lnUnit, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [hsum_eq, Int.cast_zero, zero_add] at hloop
  constructor
  · rw [div_le_iff₀ scale_r_pos]
    exact hloop.2.trans (by linarith [mul_le_mul_of_nonneg_left hser.1 scale_r_pos.le])
  · rw [le_div_iff₀ scale_r_pos]
    have hmul := mul_le_mul_of_nonneg_left hser.2 scale_r_pos.le
    rw [mul_add] at hmul; linarith [hloop.1]

lemma log_signed_atanh1 {s : ℝ} (hs : |s| < 1 / 2) :
    |Real.log ((1 + s) / (1 - s)) - 2 * s| ≤ (8 : ℝ) / 9 * |s| ^ 3 := by
  rcases le_or_gt 0 s with hsp | hsn
  · have hb := log_one_add_div_one_sub_bounds hsp (by linarith [abs_of_nonneg hsp]) 1
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one,
      mul_one, Nat.cast_one] at hb
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hsp]
    have h1s : (3 : ℝ) / 4 ≤ 1 - s ^ 2 := by rw [abs_of_nonneg hsp] at hs; nlinarith
    have hdiv : 2 * s ^ 3 / (3 * (1 - s ^ 2)) ≤ (8 : ℝ) / 9 * s ^ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hsp 3]
    linarith
  · have hsp : 0 ≤ -s := by linarith
    have hs' : -s < 1 / 2 := by rw [abs_of_neg hsn] at hs; exact hs
    have hb := log_one_add_div_one_sub_bounds hsp (by linarith) 1
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one,
      mul_one, Nat.cast_one] at hb
    have hneg : Real.log ((1 + -s) / (1 - -s)) = -Real.log ((1 + s) / (1 - s)) := by
      rw [← Real.log_inv, inv_div]; ring_nf
    rw [hneg] at hb
    rw [abs_of_neg hsn, abs_of_nonpos (by linarith)]
    have h1s : (3 : ℝ) / 4 ≤ 1 - (-s) ^ 2 := by nlinarith
    have hdiv : 2 * (-s) ^ 3 / (3 * (1 - (-s) ^ 2)) ≤ (8 : ℝ) / 9 * (-s) ^ 3 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hsp 3]
    linarith

end C71a

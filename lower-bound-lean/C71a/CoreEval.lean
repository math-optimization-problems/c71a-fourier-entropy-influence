module

public import C71a.BaseEq
public import C71a.TableBridge
public import C71a.Jet

@[expose] public section

namespace C71a


lemma iMem_eq_zero {r : ℝ} (h : IMem iZero r) : r = 0 := by
  unfold IMem iZero at h; simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at h; linarith

lemma iMem_pos_of_lo {x : I} {r : ℝ} (hx : IMem x r) (h : 0 < x.1) : 0 < r := by
  have h1 : (0 : ℝ) < (x.1 : ℝ) := by exact_mod_cast h
  exact lt_of_lt_of_le (div_pos h1 scale_r_pos) hx.1

lemma iMem_nonneg_of_lo {x : I} {r : ℝ} (hx : IMem x r) (h : 0 ≤ x.1) : 0 ≤ r := by
  have h1 : (0 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast h
  exact le_trans (div_nonneg h1 scale_r_pos.le) hx.1

lemma iMem_lt_zero_of_hi {x : I} {r : ℝ} (hx : IMem x r) (h : x.2 < 0) : r < 0 := by
  have h1 : (x.2 : ℝ) < 0 := by exact_mod_cast h
  exact lt_of_le_of_lt hx.2 (div_neg_of_neg_of_pos h1 scale_r_pos)

lemma iMem_le_of_hi_le_lo {x y : I} {r s : ℝ} (hx : IMem x r) (hy : IMem y s) (h : x.2 ≤ y.1) :
    r ≤ s := by
  have h1 : (x.2 : ℝ) ≤ (y.1 : ℝ) := by exact_mod_cast h
  exact hx.2.trans ((div_le_div_of_nonneg_right h1 scale_r_pos.le).trans hy.1)

lemma iMem_lt_one_of_hi {x : I} {r : ℝ} (hx : IMem x r) (h : x.2 < SCALE) : r < 1 := by
  have h1 : (x.2 : ℝ) < SCALE_R := by rw [← scale_cast]; exact_mod_cast h
  exact lt_of_le_of_lt hx.2 ((div_lt_one scale_r_pos).mpr h1)

lemma iMem_le_one_of_hi {x : I} {r : ℝ} (hx : IMem x r) (h : x.2 ≤ SCALE) : r ≤ 1 := by
  have h1 : (x.2 : ℝ) ≤ SCALE_R := by rw [← scale_cast]; exact_mod_cast h
  exact hx.2.trans ((div_le_one scale_r_pos).mpr h1)

lemma jMem_congr {j : J} {f g : ℝ → ℝ} (hf : JMem j f)
    (heq : ∀ b : ℝ, IMem B_INT b → f b = g b) : JMem j g := by
  obtain ⟨c, a, hc, ha, he⟩ := hf
  exact ⟨c, a, hc, ha, fun b hb => let ⟨e, hhe, hfb⟩ := he b hb; ⟨e, hhe, (heq b hb).symm.trans hfb⟩⟩

lemma jMem_eq_zero {j : J} {f : ℝ → ℝ} (hj : JMem j f) (hz : j = jZero) :
    ∀ b : ℝ, IMem B_INT b → f b = 0 := by
  subst hz; obtain ⟨c, a, hc, ha, he⟩ := hj
  have hc0 := iMem_eq_zero hc; have ha0 := iMem_eq_zero ha
  intro b hb; obtain ⟨e, hhe, hfb⟩ := he b hb
  rw [hfb, hc0, ha0, iMem_eq_zero hhe]; ring

lemma jGe_add_mem {x y : J} {f g : ℝ → ℝ} (hx : JGe x f) (hy : JMem y g) :
    JGe (jAdd x y) (fun b => f b + g b) :=
  jGe_add hx (jGe_of_jMem hy)

lemma jGe_mem_add {x y : J} {f g : ℝ → ℝ} (hx : JMem x f) (hy : JGe y g) :
    JGe (jAdd x y) (fun b => f b + g b) :=
  jGe_add (jGe_of_jMem hx) hy

lemma jGe_zero : JGe jZero (fun _ => 0) := jGe_of_jMem jMem_zero

def JMemC (c : ℝ) (j : J) (f : ℝ → ℝ) : Prop :=
  IMem j.1 c ∧ ∃ a : ℝ, IMem j.2.1 a ∧
    ∀ b : ℝ, IMem B_INT b → ∃ e : ℝ, IMem j.2.2 e ∧ f b = c + a * b + e * b ^ 2

lemma jMemC_to_jMem {c : ℝ} {j : J} {f : ℝ → ℝ} (h : JMemC c j f) : JMem j f :=
  ⟨c, h.2.choose, h.1, h.2.choose_spec.1, h.2.choose_spec.2⟩

lemma jMemC_sub_center {c : ℝ} {j : J} {f : ℝ → ℝ} (h : JMemC c j f) :
    JMem (iZero, j.2.1, j.2.2) (fun b => f b - c) := by
  obtain ⟨_, a, ha, he⟩ := h
  exact ⟨0, a, iMem_zero, ha, fun b hb => let ⟨e, hhe, hfb⟩ := he b hb; ⟨e, hhe, by linarith⟩⟩

lemma jMemC_eq_zero {c : ℝ} {j : J} {f : ℝ → ℝ} (hj : JMemC c j f) (hz : j = jZero) :
    c = 0 ∧ ∀ b : ℝ, IMem B_INT b → f b = 0 := by
  subst hz; exact ⟨iMem_eq_zero hj.1, jMem_eq_zero (jMemC_to_jMem hj) rfl⟩

lemma jMemC_zero : JMemC 0 jZero (fun _ => 0) :=
  ⟨iMem_zero, 0, iMem_zero, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMemC_one : JMemC 1 jOne (fun _ => 1) :=
  ⟨iMem_one, 0, iMem_zero, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMemC_var : JMemC 0 jVar (fun b => b) :=
  ⟨iMem_zero, 1, iMem_one, fun _ _ => ⟨0, iMem_zero, by ring⟩⟩

lemma jMemC_add {c1 c2 : ℝ} {x y : J} {f g : ℝ → ℝ}
    (hx : JMemC c1 x f) (hy : JMemC c2 y g) :
    JMemC (c1 + c2) (jAdd x y) (fun b => f b + g b) := by
  obtain ⟨hc1, a1, ha1, he1⟩ := hx; obtain ⟨hc2, a2, ha2, he2⟩ := hy
  refine ⟨iMem_add hc1 hc2, a1 + a2, iMem_add ha1 ha2, fun b hb => ?_⟩
  obtain ⟨e1, hhe1, hf⟩ := he1 b hb; obtain ⟨e2, hhe2, hg⟩ := he2 b hb
  exact ⟨e1 + e2, iMem_add hhe1 hhe2, by linarith⟩

lemma jMemC_sub' {c1 c2 : ℝ} {x y : J} {f g : ℝ → ℝ}
    (hx : JMemC c1 x f) (hy : JMemC c2 y g) :
    JMemC (c1 - c2) (jSub' x y) (fun b => f b - g b) := by
  obtain ⟨hc1, a1, ha1, he1⟩ := hx; obtain ⟨hc2, a2, ha2, he2⟩ := hy
  refine ⟨iMem_sub hc1 hc2, a1 - a2, iMem_sub ha1 ha2, fun b hb => ?_⟩
  obtain ⟨e1, hhe1, hf⟩ := he1 b hb; obtain ⟨e2, hhe2, hg⟩ := he2 b hb
  exact ⟨e1 - e2, iMem_sub hhe1 hhe2, by linarith⟩

lemma jMemC_mulI {c : ℝ} {x : J} {f : ℝ → ℝ} (hx : JMemC c x f) (n : Int) :
    JMemC (c * (n : ℝ)) (jMulI x n) (fun b => f b * (n : ℝ)) := by
  obtain ⟨hc, a, ha, he⟩ := hx
  refine ⟨iMem_mulI hc n, a * (n : ℝ), iMem_mulI ha n, fun b hb => ?_⟩
  obtain ⟨e, hhe, hf⟩ := he b hb
  exact ⟨e * (n : ℝ), iMem_mulI hhe n, by dsimp only; rw [hf]; ring⟩

lemma jMemC_mulK {c r : ℝ} {x : J} {k : I} {f : ℝ → ℝ} (hx : JMemC c x f) (hk : IMem k r) :
    JMemC (c * r) (jMulK x k) (fun b => f b * r) := by
  obtain ⟨hc, a, ha, he⟩ := hx
  refine ⟨iMem_mul hc hk, a * r, iMem_mul ha hk, fun b hb => ?_⟩
  obtain ⟨e, hhe, hf⟩ := he b hb
  exact ⟨e * r, iMem_mul hhe hk, by dsimp only; rw [hf]; ring⟩

lemma jMemC_mul {c1 c2 : ℝ} {x y : J} {f g : ℝ → ℝ}
    (hx : JMemC c1 x f) (hy : JMemC c2 y g) :
    JMemC (c1 * c2) (jMul x y) (fun b => f b * g b) := by
  obtain ⟨hc1, a1, ha1, he1⟩ := hx; obtain ⟨hc2, a2, ha2, he2⟩ := hy
  rw [jMul_eq]
  refine ⟨iMem_mul hc1 hc2, c1 * a2 + c2 * a1,
    iMem_add (iMem_mul hc1 ha2) (iMem_mul hc2 ha1), fun b hb => ?_⟩
  obtain ⟨e1, hhe1, hf⟩ := he1 b hb; obtain ⟨e2, hhe2, hg⟩ := he2 b hb
  refine ⟨c1 * e2 + c2 * e1 + (a1 + b * e1) * (a2 + b * e2),
    iMem_add (iMem_add (iMem_mul hc1 hhe2) (iMem_mul hc2 hhe1))
      (iMem_mul (iMem_add ha1 (iMem_mul hb hhe1)) (iMem_add ha2 (iMem_mul hb hhe2))),
    by dsimp only; rw [hf, hg]; ring⟩

lemma jMemC_congr {c : ℝ} {j : J} {f g : ℝ → ℝ} (hf : JMemC c j f)
    (heq : ∀ b : ℝ, IMem B_INT b → f b = g b) : JMemC c j g := by
  obtain ⟨hc, a, ha, he⟩ := hf
  exact ⟨hc, a, ha, fun b hb => let ⟨e, hhe, hfb⟩ := he b hb; ⟨e, hhe, (heq b hb).symm.trans hfb⟩⟩


def addScaledJ (acc mv : J) (c : Int) : J :=
  match c with
  | Int.ofNat 0 => acc
  | Int.ofNat 1 => jAdd acc mv
  | Int.negSucc 0 => jSub' acc mv
  | _ => jAdd acc (jMulI mv c)

lemma addScaledJ_mem {acc mv : J} {fa fm : ℝ → ℝ} (ha : JMem acc fa) (hm : JMem mv fm) (c : Int) :
    JMem (addScaledJ acc mv c) (fun b => fa b + (c : ℝ) * fm b) := by
  match c with
  | Int.ofNat 0 => exact jMem_congr ha (fun b _ => by simp)
  | Int.ofNat 1 => exact jMem_congr (jMem_add ha hm) (fun b _ => by simp)
  | Int.negSucc 0 => exact jMem_congr (jMem_sub' ha hm) (fun b _ => by simp; ring)
  | Int.ofNat (k + 2) => exact jMem_congr (jMem_add ha (jMem_mulI hm _)) (fun b _ => by ring)
  | Int.negSucc (k + 1) => exact jMem_congr (jMem_add ha (jMem_mulI hm _)) (fun b _ => by ring)

lemma addScaledJ_memC {ca cm : ℝ} {acc mv : J} {fa fm : ℝ → ℝ}
    (ha : JMemC ca acc fa) (hm : JMemC cm mv fm) (c : Int) :
    JMemC (ca + (c : ℝ) * cm) (addScaledJ acc mv c) (fun b => fa b + (c : ℝ) * fm b) := by
  match c with
  | Int.ofNat 0 =>
    change JMemC _ acc _
    rw [show ca + ((Int.ofNat 0 : Int) : ℝ) * cm = ca by simp]
    exact jMemC_congr ha (fun b _ => by simp)
  | Int.ofNat 1 =>
    change JMemC _ (jAdd acc mv) _
    rw [show ca + ((Int.ofNat 1 : Int) : ℝ) * cm = ca + cm by simp]
    exact jMemC_congr (jMemC_add ha hm) (fun b _ => by simp)
  | Int.negSucc 0 =>
    change JMemC _ (jSub' acc mv) _
    rw [show ca + ((Int.negSucc 0 : Int) : ℝ) * cm = ca - cm by simp; ring]
    exact jMemC_congr (jMemC_sub' ha hm) (fun b _ => by simp; ring)
  | Int.ofNat (k + 2) =>
    have h := jMemC_add ha (jMemC_mulI hm (Int.ofNat (k + 2)))
    rw [show ca + cm * ((Int.ofNat (k + 2) : Int) : ℝ) = ca + ((Int.ofNat (k + 2) : Int) : ℝ) * cm by ring] at h
    exact jMemC_congr h (fun b _ => by ring)
  | Int.negSucc (k + 1) =>
    have h := jMemC_add ha (jMemC_mulI hm (Int.negSucc (k + 1)))
    rw [show ca + cm * ((Int.negSucc (k + 1) : Int) : ℝ) = ca + ((Int.negSucc (k + 1) : Int) : ℝ) * cm by ring] at h
    exact jMemC_congr h (fun b _ => by ring)

def mkPow10 (x : J) : Vec J 4 :=
  if x == jZero then
    mkVec4 jOne jZero jZero jZero jZero jZero jZero jZero jZero jZero
      jZero jZero jZero jZero jZero jZero
  else
    let p2 := jMul x x; let p3 := jMul p2 x; let p4 := jMul p3 x
    let p5 := jMul p4 x; let p6 := jMul p5 x; let p7 := jMul p6 x
    let p8 := jMul p7 x; let p9 := jMul p8 x
    mkVec4 jOne x p2 p3 p4 p5 p6 p7 p8 p9 jZero jZero jZero jZero jZero jZero

lemma mkPow10_mem {xj : J} {x : ℝ → ℝ} (hx : JMem xj x) :
    ∀ d < 10, JMem (vecGet4 (mkPow10 xj) d) (fun b => x b ^ d) := by
  unfold mkPow10
  split
  · rename_i hz; simp only [beq_iff_eq] at hz
    have hx0 := jMem_eq_zero hx hz
    intro d hd
    match d with
    | 0 => exact jMem_congr jMem_one (fun b _ => by simp)
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      exact jMem_congr jMem_zero (fun b hb => by simp [hx0 b hb])
    | _ + 10 => omega
  · intro d hd
    have h2 := jMem_mul hx hx
    have h3 := jMem_mul h2 hx; have h4 := jMem_mul h3 hx; have h5 := jMem_mul h4 hx
    have h6 := jMem_mul h5 hx; have h7 := jMem_mul h6 hx; have h8 := jMem_mul h7 hx
    have h9 := jMem_mul h8 hx
    match d with
    | 0 => exact jMem_congr jMem_one (fun _ _ => by simp)
    | 1 => exact jMem_congr hx (fun _ _ => by ring)
    | 2 => exact jMem_congr h2 (fun _ _ => by ring)
    | 3 => exact jMem_congr h3 (fun _ _ => by ring)
    | 4 => exact jMem_congr h4 (fun _ _ => by ring)
    | 5 => exact jMem_congr h5 (fun _ _ => by ring)
    | 6 => exact jMem_congr h6 (fun _ _ => by ring)
    | 7 => exact jMem_congr h7 (fun _ _ => by ring)
    | 8 => exact jMem_congr h8 (fun _ _ => by ring)
    | 9 => exact jMem_congr h9 (fun _ _ => by ring)
    | _ + 10 => omega

def mkPow10V0 (x0 xU : J) : Vec J 4 :=
  let u1 := xU
  let u2 := if u1 == jZero then jZero else jMul u1 u1
  let u3 := if u1 == jZero then jZero else jMul u2 u1
  let u4 := if u1 == jZero then jZero else jMul u3 u1
  if x0 == jZero then
    mkVec4 jOne u1 u2 u3 u4 jZero jZero jZero jZero jZero jZero jZero jZero jZero jZero jZero
  else
    mkVec4 jOne u1 u2 u3 u4 (jMul x0 jOne) (jMul x0 u1) (jMul x0 u2) (jMul x0 u3) (jMul x0 u4)
      jZero jZero jZero jZero jZero jZero

lemma mkPow10V0_mem {x0j xUj : J} {x0 xU : ℝ → ℝ} (hx0 : JMem x0j x0) (hxU : JMem xUj xU) :
    ∀ d < 10, JMem (vecGet4 (mkPow10V0 x0j xUj) d) (fun b => mon10 (x0 b) (xU b) d) := by
  have hu : ∀ (u2 u3 u4 : J),
      (u2 = if xUj == jZero then jZero else jMul xUj xUj) →
      (u3 = if xUj == jZero then jZero else jMul u2 xUj) →
      (u4 = if xUj == jZero then jZero else jMul u3 xUj) →
      JMem u2 (fun b => xU b ^ 2) ∧ JMem u3 (fun b => xU b ^ 3) ∧ JMem u4 (fun b => xU b ^ 4) := by
    intro u2 u3 u4 h2 h3 h4; subst h2 h3 h4
    by_cases hz : xUj = jZero
    · have hz' : (xUj == jZero) = true := beq_iff_eq.mpr hz
      have h0 := jMem_eq_zero hxU hz
      simp only [hz', ↓reduceIte]
      exact ⟨jMem_congr jMem_zero (fun b hb => by simp [h0 b hb]),
        jMem_congr jMem_zero (fun b hb => by simp [h0 b hb]),
        jMem_congr jMem_zero (fun b hb => by simp [h0 b hb])⟩
    · have hz' : (xUj == jZero) = false := beq_false_of_ne hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte]
      have m2 := jMem_mul hxU hxU; have m3 := jMem_mul m2 hxU; have m4 := jMem_mul m3 hxU
      exact ⟨jMem_congr m2 (fun _ _ => by ring), jMem_congr m3 (fun _ _ => by ring),
        jMem_congr m4 (fun _ _ => by ring)⟩
  unfold mkPow10V0; dsimp only
  obtain ⟨h2, h3, h4⟩ := hu _ _ _ rfl rfl rfl
  split
  · rename_i hz0; simp only [beq_iff_eq] at hz0
    have h0 := jMem_eq_zero hx0 hz0
    intro d hd
    match d with
    | 0 => exact jMem_congr jMem_one (fun _ _ => by simp [mon10])
    | 1 => exact jMem_congr hxU (fun _ _ => by simp [mon10])
    | 2 => exact jMem_congr h2 (fun _ _ => by simp [mon10])
    | 3 => exact jMem_congr h3 (fun _ _ => by simp [mon10])
    | 4 => exact jMem_congr h4 (fun _ _ => by simp [mon10])
    | 5 | 6 | 7 | 8 | 9 =>
      exact jMem_congr jMem_zero (fun b hb => by simp [mon10, h0 b hb])
    | _ + 10 => omega
  · intro d hd
    match d with
    | 0 => exact jMem_congr jMem_one (fun _ _ => by simp [mon10])
    | 1 => exact jMem_congr hxU (fun _ _ => by simp [mon10])
    | 2 => exact jMem_congr h2 (fun _ _ => by simp [mon10])
    | 3 => exact jMem_congr h3 (fun _ _ => by simp [mon10])
    | 4 => exact jMem_congr h4 (fun _ _ => by simp [mon10])
    | 5 => exact jMem_congr (jMem_mul hx0 jMem_one) (fun _ _ => by simp [mon10])
    | 6 => exact jMem_congr (jMem_mul hx0 hxU) (fun _ _ => by simp [mon10])
    | 7 => exact jMem_congr (jMem_mul hx0 h2) (fun _ _ => by simp [mon10])
    | 8 => exact jMem_congr (jMem_mul hx0 h3) (fun _ _ => by simp [mon10])
    | 9 => exact jMem_congr (jMem_mul hx0 h4) (fun _ _ => by simp [mon10])
    | _ + 10 => omega

lemma mkPow10V0_memC_0var :
    ∀ d < 10, JMemC (mon10 0 0 d) (vecGet4 (mkPow10V0 jZero jVar) d) (fun b => mon10 0 b d) := by
  have hz : (jVar == jZero) = false := by decide
  have hz0 : (jZero == jZero) = true := rfl
  unfold mkPow10V0; simp only [hz, hz0, Bool.false_eq_true, ↓reduceIte]
  have h1 := jMemC_var
  have h2 := jMemC_mul h1 h1; have h3 := jMemC_mul h2 h1; have h4 := jMemC_mul h3 h1
  intro d hd
  match d with
  | 0 => rw [show mon10 0 0 0 = 1 by simp [mon10]]; exact jMemC_congr jMemC_one (fun _ _ => by simp [mon10])
  | 1 => rw [show mon10 0 0 1 = 0 by simp [mon10]]; exact jMemC_congr h1 (fun _ _ => by simp [mon10])
  | 2 => rw [show mon10 0 0 2 = 0 * 0 by simp [mon10]]; exact jMemC_congr h2 (fun _ _ => by simp [mon10]; ring)
  | 3 => rw [show mon10 0 0 3 = 0 * 0 * 0 by simp [mon10]]; exact jMemC_congr h3 (fun _ _ => by simp [mon10]; ring)
  | 4 => rw [show mon10 0 0 4 = 0 * 0 * 0 * 0 by simp [mon10]]; exact jMemC_congr h4 (fun _ _ => by simp [mon10]; ring)
  | 5 => rw [show mon10 0 0 5 = 0 by simp [mon10]]; exact jMemC_congr jMemC_zero (fun _ _ => by simp [mon10])
  | 6 => rw [show mon10 0 0 6 = 0 by simp [mon10]]; exact jMemC_congr jMemC_zero (fun _ _ => by simp [mon10])
  | 7 => rw [show mon10 0 0 7 = 0 by simp [mon10]]; exact jMemC_congr jMemC_zero (fun _ _ => by simp [mon10])
  | 8 => rw [show mon10 0 0 8 = 0 by simp [mon10]]; exact jMemC_congr jMemC_zero (fun _ _ => by simp [mon10])
  | 9 => rw [show mon10 0 0 9 = 0 by simp [mon10]]; exact jMemC_congr jMemC_zero (fun _ _ => by simp [mon10])
  | _ + 10 => omega

def evalLED (row : RowLED) (pw : Vec J 4) (cE cD : J) : J :=
  let r := row.foldl (fun (acc : J × J × J) e =>
    let mv := vecGet4 pw e.1
    if mv == jZero then acc
    else (addScaledJ acc.1 mv e.2.1, addScaledJ acc.2.1 mv e.2.2.1, addScaledJ acc.2.2 mv e.2.2.2))
    (jZero, jZero, jZero)
  jMulK (jAdd (jAdd r.1 (jMul cE r.2.1)) (jMul cD r.2.2)) Q_INT

def evalLD (row : RowLD) (pw : Vec J 4) (mI : I) : J :=
  let r := row.foldl (fun (acc : J × J) e =>
    let mv := vecGet4 pw e.1
    if mv == jZero then acc
    else (addScaledJ acc.1 mv e.2.1, addScaledJ acc.2 mv e.2.2))
    (jZero, jZero)
  jMulK (jAdd r.1 (jMulK r.2 mI)) Q_INT

def evalArm (row : RowArm) (pw : Vec J 4) (mI : I) (cEc cDc : J) : J :=
  let r := row.foldl (fun (acc : J × J × J × J) e =>
    let mv := vecGet4 pw e.1
    if mv == jZero then acc
    else (addScaledJ acc.1 mv e.2.1, addScaledJ acc.2.1 mv e.2.2.1,
          addScaledJ acc.2.2.1 mv e.2.2.2.1, addScaledJ acc.2.2.2 mv e.2.2.2.2))
    (jZero, jZero, jZero, jZero)
  jMulK (jAdd (jAdd (jAdd r.1 (jMulK r.2.1 mI)) (jMul cEc r.2.2.1)) (jMul cDc r.2.2.2)) Q_INT

private lemma foldl_addScaled_mem {α : Type} (idx : α → Nat) (coef : α → Int)
    (pw : Vec J 4) (w : Nat → ℝ → ℝ) (hpw : ∀ d < 10, JMem (vecGet4 pw d) (w d)) :
    ∀ (l : List α) (acc : J) (fa : ℝ → ℝ),
      (∀ e ∈ l, idx e < 10) → JMem acc fa →
      JMem (l.foldl (fun a e => let mv := vecGet4 pw (idx e); if mv == jZero then a else addScaledJ a mv (coef e)) acc)
        (fun b => fa b + (l.map fun e => (coef e : ℝ) * w (idx e) b).sum)
  | [], acc, fa, _, ha => by simpa using ha
  | e :: es, acc, fa, hlt, ha => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have he := hlt e List.mem_cons_self
    have hm := hpw (idx e) he
    have hstep : JMem (let mv := vecGet4 pw (idx e); if mv == jZero then acc else addScaledJ acc mv (coef e))
        (fun b => fa b + (coef e : ℝ) * w (idx e) b) := by
      dsimp only; split
      · rename_i hz; simp only [beq_iff_eq] at hz
        have h0 := jMem_eq_zero hm hz
        exact jMem_congr ha (fun b hb => by simp [h0 b hb])
      · exact addScaledJ_mem ha hm (coef e)
    exact jMem_congr
      (foldl_addScaled_mem idx coef pw w hpw es _ _ (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hstep)
      (fun b _ => by ring)

private lemma foldl_addScaled_memC {α : Type} (idx : α → Nat) (coef : α → Int)
    (pw : Vec J 4) (cw : Nat → ℝ) (w : Nat → ℝ → ℝ)
    (hpw : ∀ d < 10, JMemC (cw d) (vecGet4 pw d) (w d)) :
    ∀ (l : List α) (acc : J) (ca : ℝ) (fa : ℝ → ℝ),
      (∀ e ∈ l, idx e < 10) → JMemC ca acc fa →
      JMemC (ca + (l.map fun e => (coef e : ℝ) * cw (idx e)).sum)
        (l.foldl (fun a e => let mv := vecGet4 pw (idx e); if mv == jZero then a else addScaledJ a mv (coef e)) acc)
        (fun b => fa b + (l.map fun e => (coef e : ℝ) * w (idx e) b).sum)
  | [], acc, ca, fa, _, ha => by simpa using ha
  | e :: es, acc, ca, fa, hlt, ha => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hm := hpw (idx e) (hlt e List.mem_cons_self)
    have hstep : JMemC (ca + (coef e : ℝ) * cw (idx e))
        (let mv := vecGet4 pw (idx e); if mv == jZero then acc else addScaledJ acc mv (coef e))
        (fun b => fa b + (coef e : ℝ) * w (idx e) b) := by
      dsimp only; split
      · rename_i hz; simp only [beq_iff_eq] at hz
        obtain ⟨hc0, hf0⟩ := jMemC_eq_zero hm hz
        rw [hc0, mul_zero, add_zero]
        exact jMemC_congr ha (fun b hb => by simp [hf0 b hb])
      · exact addScaledJ_memC ha hm (coef e)
    have hrec := foldl_addScaled_memC idx coef pw cw w hpw es _ _ _
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hstep
    rw [show ca + (coef e : ℝ) * cw (idx e) + (es.map fun e => (coef e : ℝ) * cw (idx e)).sum =
      ca + ((coef e : ℝ) * cw (idx e) + (es.map fun e => (coef e : ℝ) * cw (idx e)).sum) by ring] at hrec
    exact jMemC_congr hrec (fun b _ => by ring)

private lemma evalLED_proj (row : RowLED) (pw : Vec J 4) :
    ∀ a : J × J × J,
      let f := fun (acc : J × J × J) (e : Nat × Int × Int × Int) =>
        let mv := vecGet4 pw e.1
        if mv == jZero then acc
        else (addScaledJ acc.1 mv e.2.1, addScaledJ acc.2.1 mv e.2.2.1, addScaledJ acc.2.2 mv e.2.2.2)
      let g := fun (cf : Nat × Int × Int × Int → Int) (x : J) (e : Nat × Int × Int × Int) =>
        let mv := vecGet4 pw e.1; if mv == jZero then x else addScaledJ x mv (cf e)
      (row.foldl f a).1 = row.foldl (g fun e => e.2.1) a.1 ∧
      (row.foldl f a).2.1 = row.foldl (g fun e => e.2.2.1) a.2.1 ∧
      (row.foldl f a).2.2 = row.foldl (g fun e => e.2.2.2) a.2.2 := by
  induction row with
  | nil => intro a; exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    intro a; simp only [List.foldl_cons]
    by_cases hz : (vecGet4 pw e.1 == jZero) = true
    · simp only [hz, ↓reduceIte]; exact ih a
    · simp only [hz]; exact ih _

private lemma evalLD_proj (row : RowLD) (pw : Vec J 4) :
    ∀ a : J × J,
      let f := fun (acc : J × J) (e : Nat × Int × Int) =>
        let mv := vecGet4 pw e.1
        if mv == jZero then acc else (addScaledJ acc.1 mv e.2.1, addScaledJ acc.2 mv e.2.2)
      let g := fun (cf : Nat × Int × Int → Int) (x : J) (e : Nat × Int × Int) =>
        let mv := vecGet4 pw e.1; if mv == jZero then x else addScaledJ x mv (cf e)
      (row.foldl f a).1 = row.foldl (g fun e => e.2.1) a.1 ∧
      (row.foldl f a).2 = row.foldl (g fun e => e.2.2) a.2 := by
  induction row with
  | nil => intro a; exact ⟨rfl, rfl⟩
  | cons e es ih =>
    intro a; simp only [List.foldl_cons]
    by_cases hz : (vecGet4 pw e.1 == jZero) = true
    · simp only [hz, ↓reduceIte]; exact ih a
    · simp only [hz]; exact ih _

private lemma evalArm_proj (row : RowArm) (pw : Vec J 4) :
    ∀ a : J × J × J × J,
      let f := fun (acc : J × J × J × J) (e : Nat × Int × Int × Int × Int) =>
        let mv := vecGet4 pw e.1
        if mv == jZero then acc
        else (addScaledJ acc.1 mv e.2.1, addScaledJ acc.2.1 mv e.2.2.1,
              addScaledJ acc.2.2.1 mv e.2.2.2.1, addScaledJ acc.2.2.2 mv e.2.2.2.2)
      let g := fun (cf : Nat × Int × Int × Int × Int → Int) (x : J) (e : Nat × Int × Int × Int × Int) =>
        let mv := vecGet4 pw e.1; if mv == jZero then x else addScaledJ x mv (cf e)
      (row.foldl f a).1 = row.foldl (g fun e => e.2.1) a.1 ∧
      (row.foldl f a).2.1 = row.foldl (g fun e => e.2.2.1) a.2.1 ∧
      (row.foldl f a).2.2.1 = row.foldl (g fun e => e.2.2.2.1) a.2.2.1 ∧
      (row.foldl f a).2.2.2 = row.foldl (g fun e => e.2.2.2.2) a.2.2.2 := by
  induction row with
  | nil => intro a; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e es ih =>
    intro a; simp only [List.foldl_cons]
    by_cases hz : (vecGet4 pw e.1 == jZero) = true
    · simp only [hz, ↓reduceIte]; exact ih a
    · simp only [hz]; exact ih _

lemma evalLED_mem {row : RowLED} {pw : Vec J 4} {cEj cDj : J}
    {w : Nat → ℝ → ℝ} {cE cD : ℝ → ℝ}
    (hlt : ∀ e ∈ row, e.1 < 10) (hpw : ∀ d < 10, JMem (vecGet4 pw d) (w d))
    (hcE : JMem cEj cE) (hcD : JMem cDj cD) :
    JMem (evalLED row pw cEj cDj) (fun b =>
      ((row.map fun e => (e.2.1 : ℝ) * w e.1 b).sum +
       cE b * (row.map fun e => (e.2.2.1 : ℝ) * w e.1 b).sum +
       cD b * (row.map fun e => (e.2.2.2 : ℝ) * w e.1 b).sum) / 256) := by
  unfold evalLED; dsimp only
  obtain ⟨p1, p2, p3⟩ := evalLED_proj row pw (jZero, jZero, jZero)
  rw [p1, p2, p3]
  have h1 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int => e.1) (fun e => e.2.1) pw w hpw row jZero _ hlt jMem_zero
  have h2 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int => e.1) (fun e => e.2.2.1) pw w hpw row jZero _ hlt jMem_zero
  have h3 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int => e.1) (fun e => e.2.2.2) pw w hpw row jZero _ hlt jMem_zero
  exact jMem_congr (jMem_mulK (jMem_add (jMem_add h1 (jMem_mul hcE h2)) (jMem_mul hcD h3)) iMem_Q)
    (fun b _ => by ring)

lemma evalLD_mem {row : RowLD} {pw : Vec J 4} {mI : I} {w : Nat → ℝ → ℝ} {m : ℝ}
    (hlt : ∀ e ∈ row, e.1 < 10) (hpw : ∀ d < 10, JMem (vecGet4 pw d) (w d)) (hm : IMem mI m) :
    JMem (evalLD row pw mI) (fun b =>
      ((row.map fun e => (e.2.1 : ℝ) * w e.1 b).sum +
       m * (row.map fun e => (e.2.2 : ℝ) * w e.1 b).sum) / 256) := by
  unfold evalLD; dsimp only
  obtain ⟨p1, p2⟩ := evalLD_proj row pw (jZero, jZero)
  rw [p1, p2]
  have h1 := foldl_addScaled_mem (fun e : Nat × Int × Int => e.1) (fun e => e.2.1) pw w hpw row jZero _ hlt jMem_zero
  have h2 := foldl_addScaled_mem (fun e : Nat × Int × Int => e.1) (fun e => e.2.2) pw w hpw row jZero _ hlt jMem_zero
  exact jMem_congr (jMem_mulK (jMem_add h1 (jMem_mulK h2 hm)) iMem_Q) (fun b _ => by ring)

lemma evalLD_memC {row : RowLD} {pw : Vec J 4} {mI : I} {cw : Nat → ℝ} {w : Nat → ℝ → ℝ} {m : ℝ}
    (hlt : ∀ e ∈ row, e.1 < 10) (hpw : ∀ d < 10, JMemC (cw d) (vecGet4 pw d) (w d)) (hm : IMem mI m) :
    JMemC (((row.map fun e => (e.2.1 : ℝ) * cw e.1).sum +
            m * (row.map fun e => (e.2.2 : ℝ) * cw e.1).sum) / 256)
      (evalLD row pw mI) (fun b =>
      ((row.map fun e => (e.2.1 : ℝ) * w e.1 b).sum +
       m * (row.map fun e => (e.2.2 : ℝ) * w e.1 b).sum) / 256) := by
  unfold evalLD; dsimp only
  obtain ⟨p1, p2⟩ := evalLD_proj row pw (jZero, jZero)
  rw [p1, p2]
  have h1 := foldl_addScaled_memC (fun e : Nat × Int × Int => e.1) (fun e => e.2.1) pw cw w hpw row jZero 0 _ hlt jMemC_zero
  have h2 := foldl_addScaled_memC (fun e : Nat × Int × Int => e.1) (fun e => e.2.2) pw cw w hpw row jZero 0 _ hlt jMemC_zero
  have hc := jMemC_mulK (jMemC_add h1 (jMemC_mulK h2 hm)) iMem_Q
  rw [show ((0 + (row.map fun e => (e.2.1 : ℝ) * cw e.1).sum) +
      (0 + (row.map fun e => (e.2.2 : ℝ) * cw e.1).sum) * m) * ((1 : ℝ) / 256) =
      ((row.map fun e => (e.2.1 : ℝ) * cw e.1).sum +
       m * (row.map fun e => (e.2.2 : ℝ) * cw e.1).sum) / 256 by ring] at hc
  exact jMemC_congr hc (fun b _ => by ring)

lemma evalArm_mem {row : RowArm} {pw : Vec J 4} {mI : I} {cEcj cDcj : J}
    {w : Nat → ℝ → ℝ} {m : ℝ} {cEc cDc : ℝ → ℝ}
    (hlt : ∀ e ∈ row, e.1 < 10) (hpw : ∀ d < 10, JMem (vecGet4 pw d) (w d))
    (hm : IMem mI m) (hcEc : JMem cEcj cEc) (hcDc : JMem cDcj cDc) :
    JMem (evalArm row pw mI cEcj cDcj) (fun b =>
      ((row.map fun e => (e.2.1 : ℝ) * w e.1 b).sum +
       m * (row.map fun e => (e.2.2.1 : ℝ) * w e.1 b).sum +
       cEc b * (row.map fun e => (e.2.2.2.1 : ℝ) * w e.1 b).sum +
       cDc b * (row.map fun e => (e.2.2.2.2 : ℝ) * w e.1 b).sum) / 256) := by
  unfold evalArm; dsimp only
  obtain ⟨p1, p2, p3, p4⟩ := evalArm_proj row pw (jZero, jZero, jZero, jZero)
  rw [p1, p2, p3, p4]
  have h1 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int × Int => e.1) (fun e => e.2.1) pw w hpw row jZero _ hlt jMem_zero
  have h2 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int × Int => e.1) (fun e => e.2.2.1) pw w hpw row jZero _ hlt jMem_zero
  have h3 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int × Int => e.1) (fun e => e.2.2.2.1) pw w hpw row jZero _ hlt jMem_zero
  have h4 := foldl_addScaled_mem (fun e : Nat × Int × Int × Int × Int => e.1) (fun e => e.2.2.2.2) pw w hpw row jZero _ hlt jMem_zero
  exact jMem_congr
    (jMem_mulK (jMem_add (jMem_add (jMem_add h1 (jMem_mulK h2 hm)) (jMem_mul hcEc h3)) (jMem_mul hcDc h4)) iMem_Q)
    (fun b _ => by ring)


def CtOk (mr : ℝ) (ct : Vec Anchor 4) : Prop :=
  ∀ ki : Nat, ki < 12 →
    let a := vecGet4 ct ki
    let pk := PAIR_KEYS.getD ki (0, 0)
    AnchorOk a ∧ IMem a.1 (|((pk.1 : ℝ) + mr * (pk.2 : ℝ)) / 256|)

def addOrb (ln2 iv lgB : I) (ct : Vec Anchor 4) (ws lws fs : J) (mult ki : Nat)
    (acc : J × Bool) : J × Bool :=
  let hv := if ki == 12 then hjZero ln2 lgB fs else hjNear iv (vecGet4 ct ki) fs
  let term := jMul ws (jSub' hv.1 (jMul (jSq fs) lws))
  (jAdd acc.1 (jMulI term (mult : Int)), acc.2 && hv.2 && (ki ≤ 12))

lemma addOrb_sound {ln2 iv lgB : I} {ct : Vec Anchor 4} {mr : ℝ}
    {ws lws fs : J} {wf ff fa : ℝ → ℝ} {mult ki : Nat} {acc : J × Bool}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hws : JMem ws wf)
    (hlws : JMem lws (fun b => Real.log (wf b) / Real.log 2))
    (hfs : JMem fs ff) (ha : JMem acc.1 fa)
    (hok : (addOrb ln2 iv lgB ct ws lws fs mult ki acc).2 = true) :
    JMem (addOrb ln2 iv lgB ct ws lws fs mult ki acc).1 (fun b =>
      fa b + (mult : ℝ) * (wf b * (entTerm (ff b) - (ff b) ^ 2 * (Real.log (wf b) / Real.log 2)))) := by
  unfold addOrb at hok ⊢; dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hhv : JMem (if ki == 12 then hjZero ln2 lgB fs else hjNear iv (vecGet4 ct ki) fs).1
      (fun b => entTerm (ff b)) := by
    by_cases h12 : ki = 12
    · have hb : (ki == 12) = true := beq_iff_eq.mpr h12
      simp only [hb, ↓reduceIte] at hok ⊢
      exact hjZero_sound hln2 hlgB hfs hok.1.2
    · have hb : (ki == 12) = false := beq_false_of_ne h12
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hki : ki < 12 := by omega
      obtain ⟨hanc, hmem⟩ := hct ki hki
      exact hjNear_sound hiv hanc (iMem_le_bounds hmem) hfs hok.1.2
  have ht := jMem_mul hws (jMem_sub' hhv (jMem_mul (jMem_sq hfs) hlws))
  exact jMem_congr (jMem_add ha (jMem_mulI ht (mult : Int))) (fun b _ => by push_cast; ring)

lemma neg_entH_of_pos {p : ℝ} (hp : 0 < p) : -entH p = p * (Real.log p / Real.log 2) := by
  simp [entH, hp.ne']

lemma edge0_sound {iv : I} (hiv : IMem iv (Real.log 2)⁻¹) {xUj xVj : J} {xU xV : ℝ → ℝ}
    (hxU : JMem xUj xU) (hxV : JMem xVj xV) (hok : (edge0 iv xUj xVj).2.2 = true) (x0 : ℝ → ℝ)
    (hx0 : ∀ b, IMem B_INT b → |x0 b| < 1) :
    (∀ b, IMem B_INT b → |xU b| < 1 ∧ |xV b| < 1) ∧
    JMem (edge0 iv xUj xVj).1 (fun b => edgeQ (bias3 (x0 b) (xU b) (xV b)) 0) ∧
    JMem (edge0 iv xUj xVj).2.1 (fun b => edgeEstar (bias3 (x0 b) (xU b) (xV b)) 0) := by
  unfold edge0 at hok ⊢; dsimp only at hok ⊢
  have nU := jMem_neg hxU
  have hfa : List.Forall₂ JMem [jNeg xUj, jNeg xUj, jNeg xUj, jNeg xUj, xVj, xVj, xVj, xVj]
      [fun b => -xU b, fun b => -xU b, fun b => -xU b, fun b => -xU b, xV, xV, xV, xV] := by
    exact .cons nU (.cons nU (.cons nU (.cons nU (.cons hxV (.cons hxV (.cons hxV (.cons hxV .nil)))))))
  obtain ⟨hbnd, hQ, hE⟩ := edgeFold_sound hiv _ _ hfa hok
  have hbd : ∀ b, IMem B_INT b → |xU b| < 1 ∧ |xV b| < 1 := fun b hb =>
    ⟨by simpa using hbnd (fun b => -xU b) (by simp) b hb, hbnd xV (by simp) b hb⟩
  refine ⟨hbd, ?_, ?_⟩
  · refine jMem_congr hQ (fun b hb => ?_)
    have hvb : ValidBias (bias3 (x0 b) (xU b) (xV b)) := fun i => by
      unfold bias3; split; exact hx0 b hb; split; exact (hbd b hb).2; exact (hbd b hb).1
    rw [(edge0_exact hvb).1]; simp
  · refine jMem_congr hE (fun b hb => ?_)
    have hvb : ValidBias (bias3 (x0 b) (xU b) (xV b)) := fun i => by
      unfold bias3; split; exact hx0 b hb; split; exact (hbd b hb).2; exact (hbd b hb).1
    rw [(edge0_exact hvb).2]; simp

lemma edge1_sound {iv : I} (hiv : IMem iv (Real.log 2)⁻¹) {x0j xUj xVj : J} {x0 xU xV : ℝ → ℝ}
    (hx0 : JMem x0j x0) (hxU : JMem xUj xU) (hxV : JMem xVj xV)
    (hok : (edge1 iv x0j xUj xVj).2.2 = true) :
    (∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1 ∧ |xV b| < 1) ∧
    JMem (edge1 iv x0j xUj xVj).1 (fun b => edgeQ (bias3 (x0 b) (xU b) (xV b)) 1) ∧
    JMem (edge1 iv x0j xUj xVj).2.1 (fun b => edgeEstar (bias3 (x0 b) (xU b) (xV b)) 1) := by
  unfold edge1 at hok ⊢; dsimp only at hok ⊢
  have n0 := jMem_neg hx0; have nU := jMem_neg hxU; have nV := jMem_neg hxV
  have hfa : List.Forall₂ JMem [jNeg x0j, jNeg xUj, xUj, xUj, jNeg xVj, xVj, jNeg xVj, xVj]
      [fun b => -x0 b, fun b => -xU b, xU, xU, fun b => -xV b, xV, fun b => -xV b, xV] :=
    List.Forall₂.cons n0 (List.Forall₂.cons nU (List.Forall₂.cons hxU (List.Forall₂.cons hxU
      (List.Forall₂.cons nV (List.Forall₂.cons hxV (List.Forall₂.cons nV
        (List.Forall₂.cons hxV List.Forall₂.nil)))))))
  obtain ⟨hbnd, hQ, hE⟩ := edgeFold_sound hiv _ _ hfa hok
  have hbd : ∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1 ∧ |xV b| < 1 := fun b hb =>
    ⟨by simpa using hbnd (fun b => -x0 b) (by simp) b hb,
     hbnd xU (by simp) b hb, hbnd xV (by simp) b hb⟩
  refine ⟨hbd, ?_, ?_⟩
  · refine jMem_congr hQ (fun b hb => ?_)
    have hvb : ValidBias (bias3 (x0 b) (xU b) (xV b)) := fun i => by
      unfold bias3; split; exact (hbd b hb).1; split; exact (hbd b hb).2.2; exact (hbd b hb).2.1
    rw [(edge1_exact hvb).1]; simp
  · refine jMem_congr hE (fun b hb => ?_)
    have hvb : ValidBias (bias3 (x0 b) (xU b) (xV b)) := fun i => by
      unfold bias3; split; exact (hbd b hb).1; split; exact (hbd b hb).2.2; exact (hbd b hb).2.1
    rw [(edge1_exact hvb).2]; simp

lemma edge4_sound {iv : I} (hiv : IMem iv (Real.log 2)⁻¹) {x0j xUj xVj : J} {x0 xU xV : ℝ → ℝ}
    (hx0 : JMem x0j x0) (hxU : JMem xUj xU) (hxV : JMem xVj xV)
    (hok : (edge4 iv x0j xUj xVj).2.2 = true) :
    (∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1 ∧ |xV b| < 1) ∧
    JMem (edge4 iv x0j xUj xVj).1 (fun b => edgeQ (bias3 (x0 b) (xU b) (xV b)) 4) ∧
    JMem (edge4 iv x0j xUj xVj).2.1 (fun b => edgeEstar (bias3 (x0 b) (xU b) (xV b)) 4) := by
  unfold edge4 at hok ⊢; dsimp only at hok ⊢
  have nU := jMem_neg hxU; have nV := jMem_neg hxV
  have hfa : List.Forall₂ JMem [x0j, jNeg xUj, xUj, jNeg xUj, jNeg xVj, xUj, jNeg xVj, xVj]
      [x0, fun b => -xU b, xU, fun b => -xU b, fun b => -xV b, xU, fun b => -xV b, xV] :=
    List.Forall₂.cons hx0 (List.Forall₂.cons nU (List.Forall₂.cons hxU (List.Forall₂.cons nU
      (List.Forall₂.cons nV (List.Forall₂.cons hxU (List.Forall₂.cons nV
        (List.Forall₂.cons hxV List.Forall₂.nil)))))))
  obtain ⟨hbnd, hQ, hE⟩ := edgeFold_sound hiv _ _ hfa hok
  have hbd : ∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1 ∧ |xV b| < 1 := fun b hb =>
    ⟨hbnd x0 (by simp) b hb, hbnd xU (by simp) b hb, hbnd xV (by simp) b hb⟩
  refine ⟨hbd, ?_, ?_⟩
  · refine jMem_congr hQ (fun b hb => ?_)
    have hvb : ValidBias (bias3 (x0 b) (xU b) (xV b)) := fun i => by
      unfold bias3; split; exact (hbd b hb).1; split; exact (hbd b hb).2.2; exact (hbd b hb).2.1
    rw [(edge4_exact hvb).1]; simp
  · refine jMem_congr hE (fun b hb => ?_)
    have hvb : ValidBias (bias3 (x0 b) (xU b) (xV b)) := fun i => by
      unfold bias3; split; exact (hbd b hb).1; split; exact (hbd b hb).2.2; exact (hbd b hb).2.1
    rw [(edge4_exact hvb).2]; simp


private lemma allRows_parts :
    checkRowLED L_VEC E_VEC D_VEC 0 G72_U_LED = true ∧
    checkRowLED L_VEC E_VEC D_VEC 1 G72_P_LED = true ∧
    G72_ROWS_LED.length = G72_ORBS.length ∧
    (List.zipWith (fun o r => checkRowLED L_VEC E_VEC D_VEC o.1 r) G72_ORBS G72_ROWS_LED).all id = true ∧
    checkRowLD L_VEC D_VEC 0 G72_U_LD = true ∧
    checkRowLD L_VEC D_VEC 1 G72_P_LD = true ∧
    G72_ROWS_LD.length = G72_ORBS.length ∧
    (List.zipWith (fun o r => checkRowLD L_VEC D_VEC o.1 r) G72_ORBS G72_ROWS_LD).all id = true ∧
    checkRowArm L_VEC D_VEC EC_VEC DC_VEC 0 D4_U_ARM = true ∧
    checkRowArm L_VEC D_VEC EC_VEC DC_VEC 1 D4_P0_ARM = true ∧
    checkRowArm L_VEC D_VEC EC_VEC DC_VEC 2 D4_P1_ARM = true ∧
    checkRowArm L_VEC D_VEC EC_VEC DC_VEC 16 D4_P4_ARM = true ∧
    D4_ROWS_ARM.length = D4_ORBS.length ∧
    (List.zipWith (fun o r => checkRowArm L_VEC D_VEC EC_VEC DC_VEC o.1 r) D4_ORBS D4_ROWS_ARM).all id = true ∧
    checkRowLDV0 L_VEC D_VEC 0 D4_U_LD = true ∧
    checkRowLDV0 L_VEC D_VEC 1 D4_P0_LD = true ∧
    checkRowLDV0 L_VEC D_VEC 2 D4_P1_LD = true ∧
    checkRowLDV0 L_VEC D_VEC 16 D4_P4_LD = true ∧
    D4_ROWS_LD.length = D4_ORBS.length ∧
    (List.zipWith (fun o r => checkRowLDV0 L_VEC D_VEC o.1 r) D4_ORBS D4_ROWS_LD).all id = true ∧
    checkRowZ L_VEC D_VEC 0 Z_U_ROW = true ∧
    checkRowZ L_VEC D_VEC 1 Z_P0_ROW = true ∧
    checkRowZ L_VEC D_VEC 2 Z_P1_ROW = true ∧
    checkRowZ L_VEC D_VEC 16 Z_P4_ROW = true ∧
    Z_ROWS.length = D4_ORBS.length ∧
    (List.zipWith (fun o r => checkRowZ L_VEC D_VEC o.1 r) D4_ORBS Z_ROWS).all id = true := by
  have h := allRowsCheck_ok
  unfold allRowsCheck at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩

private lemma g72_orbs_bounds : ∀ o ∈ G72_ORBS, o.1 < 512 ∧ o.2.2.1 < 10 ∧ o.2.2.2 ≤ 12 := by
  have h := orbitsCheck_ok; unfold orbitsCheck at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  have hp := pairKeysCheck_ok; unfold pairKeysCheck at hp; dsimp only at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rintro ⟨r, mult, sz, ki⟩ ho
  have ho' := h.1.1.2 (r, mult, sz, ki) ho
  have hp' := hp.1.2 (r, mult, sz, ki) ho
  dsimp only at ho' hp' ⊢
  refine ⟨ho'.1.1.1, ?_, ?_⟩
  · rw [ho'.1.2, popcnt9_eq]; exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by decide))
  · by_cases h12 : ki = 12
    · omega
    · simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hp'; omega

private lemma d4_orbs_bounds :
    ∀ o ∈ D4_ORBS, o.1 < 512 ∧ o.2.2.1 < 2 ∧ o.2.2.2.1 < 5 ∧ o.2.2.2.2.1 < 5 ∧ o.2.2.2.2.2 ≤ 12 := by
  have h := orbitsCheck_ok; unfold orbitsCheck at h; dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  have hp := pairKeysCheck_ok; unfold pairKeysCheck at hp; dsimp only at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rintro ⟨r, mult, h0, nU, nV, ki⟩ ho
  have ho' := h.2 (r, mult, h0, nU, nV, ki) ho
  have hp' := hp.2 (r, mult, h0, nU, nV, ki) ho
  dsimp only at ho' hp' ⊢
  refine ⟨ho'.1.1.1.1.1, ?_, ?_, ?_, ?_⟩
  · rw [ho'.1.1.1.2]; omega
  · rw [ho'.1.1.2]; exact Nat.lt_succ_of_le (popcntU_le r)
  · rw [ho'.1.2]; exact Nat.lt_succ_of_le (popcntV_le r)
  · by_cases h12 : ki = 12
    · omega
    · simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hp'; omega

lemma coreFhat_empty_eq_expB (cE cD cEc cDc : ℝ) {x0 xU xV : ℝ}
    (hx : ValidBias (bias3 x0 xU xV)) :
    coreFhat cE cD cEc cDc x0 xU xV ∅ =
      expB (bias3 x0 xU xV)
        (coreCond (fun i => cE + if isV i then cEc else 0) (fun i => cD + if isV i then cDc else 0)) := by
  have h := fhatB_eq_uniform_shift hx
    (coreCond (fun i => cE + if isV i then cEc else 0) (fun i => cD + if isV i then cDc else 0)) ∅
  rw [fhatB_empty] at h; rw [h]; unfold coreFhat; simp

lemma coreFhat_single_eq (cE cD cEc cDc : ℝ) {x0 xU xV : ℝ}
    (hx : ValidBias (bias3 x0 xU xV)) (i : Fin 9) :
    coreFhat cE cD cEc cDc x0 xU xV {i} =
      fhatB (bias3 x0 xU xV)
        (coreCond (fun j => cE + if isV j then cEc else 0) (fun j => cD + if isV j then cDc else 0)) {i} /
      Real.sqrt (1 - (bias3 x0 xU xV i) ^ 2) := by
  have h := fhatB_eq_uniform_shift hx
    (coreCond (fun j => cE + if isV j then cEc else 0) (fun j => cD + if isV j then cDc else 0)) {i}
  have hsp : Real.sqrt (1 - (bias3 x0 xU xV i) ^ 2) ≠ 0 := (validBias_sqrt_pos hx i).ne'
  rw [h, Finset.prod_singleton, mul_div_cancel_left₀ _ hsp]; rfl

def g72Loop {ρ : Type} (ln2 iv lgB : I) (ct : Vec Anchor 4 × Vec J 4) (lv : J)
    (eval : ρ → J) : List (Nat × Nat × Nat × Nat) → List ρ → J × Bool → J × Bool
  | [], [], acc => acc
  | (_, mult, sz, ki) :: os, row :: rs, acc =>
    let ws := vecGet4 ct.2 sz
    let lws := addScaledJ jZero lv (sz : Int)
    g72Loop ln2 iv lgB ct lv eval os rs (addOrb ln2 iv lgB ct.1 ws lws (eval row) mult ki acc)
  | _, _, acc => (acc.1, false)

private lemma g72Loop_ok_init {ρ : Type} (ln2 iv lgB : I) (ct : Vec Anchor 4 × Vec J 4) (lv : J)
    (eval : ρ → J) :
    ∀ (os : List (Nat × Nat × Nat × Nat)) (rs : List ρ) (acc : J × Bool),
      (g72Loop ln2 iv lgB ct lv eval os rs acc).2 = true → acc.2 = true
  | [], [], acc, h => h
  | [], _ :: _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => Bool.noConfusion h
  | (_, _, _, _) :: os, _ :: rs, acc, h => by
    have h1 := g72Loop_ok_init ln2 iv lgB ct lv eval os rs _ h
    unfold addOrb at h1; simp only [Bool.and_eq_true] at h1; exact h1.1.1

private lemma g72Loop_sound {ρ : Type} {ln2 iv lgB : I} {ct : Vec Anchor 4}
    {mr : ℝ} {x : ℝ → ℝ} {eval : ρ → J} {fval : Nat → ℝ → ℝ} {chk : Nat → ρ → Bool}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (pvj : Vec J 4) (lvj : J)
    (hpv : ∀ d < 10, JMem (vecGet4 pvj d) (fun b => (1 - x b ^ 2) ^ d))
    (hlv : JMem lvj (fun b => Real.log (1 - x b ^ 2) / Real.log 2))
    (heval : ∀ r row, r < 512 → chk r row = true → JMem (eval row) (fval r))
    (os : List (Nat × Nat × Nat × Nat)) (rs : List ρ) :
    ∀ (acc : J × Bool) (fa : ℝ → ℝ),
      JMem acc.1 fa →
      (∀ o ∈ os, o.1 < 512 ∧ o.2.2.1 < 10) →
      rs.length = os.length →
      (List.zipWith (fun o row => chk o.1 row) os rs).all id = true →
      (g72Loop ln2 iv lgB (ct, pvj) lvj eval os rs acc).2 = true →
      JMem (g72Loop ln2 iv lgB (ct, pvj) lvj eval os rs acc).1 (fun b =>
        fa b + (os.map fun o =>
          let w := (1 - x b ^ 2) ^ o.2.2.1
          let f := fval o.1 b
          (o.2.1 : ℝ) * (w * (entTerm f - f ^ 2 * (Real.log w / Real.log 2)))).sum) := by
  induction os generalizing rs with
  | nil =>
    intro acc fa ha _ hlen _ _
    cases rs with
    | nil => simpa [g72Loop] using ha
    | cons _ _ => simp at hlen
  | cons o os ih =>
    intro acc fa ha hbnd hlen hzip hok
    cases rs with
    | nil => simp at hlen
    | cons row rs =>
      rcases o with ⟨r, mult, sz, ki⟩
      simp only [g72Loop] at hok ⊢
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hzip
      have ho := hbnd (r, mult, sz, ki) List.mem_cons_self
      have hlws : JMem (addScaledJ jZero lvj (sz : Int))
          (fun b => Real.log ((1 - x b ^ 2) ^ sz) / Real.log 2) :=
        jMem_congr (addScaledJ_mem jMem_zero hlv (sz : Int)) (fun b _ => by
          rw [Real.log_pow]; push_cast; ring)
      have hstep_ok := g72Loop_ok_init ln2 iv lgB (ct, pvj) lvj eval os rs _ hok
      have hstep := addOrb_sound hln2 hiv hlgB hct (hpv sz ho.2) hlws
        (heval r row ho.1 hzip.1) ha hstep_ok
      exact jMem_congr (ih rs _ _ hstep (fun o' ho' => hbnd o' (List.mem_cons_of_mem _ ho'))
        (by simpa using hlen) hzip.2 hok) (fun b _ => by simp only [List.map_cons, List.sum_cons]; ring)

def coreG72LED (ln2 iv lgB : I) (cE cD x : J) (ct : Vec Anchor 4) : J × J × J × Bool :=
  let pw := mkPow10 x
  let v := jSub' jOne (jSq x)
  let pv := mkPow10 v
  let lv := logj1 iv v
  let u := evalLED G72_U_LED pw cE cD
  let p := evalLED G72_P_LED pw cE cD
  let mass := jSub' jOne (jSq u)
  let lm := logj1 iv mass
  let psi0 := jSub' (jMul mass (jAdd lm.1 (jConst C_INT))) (jMulK (jMulI (jMul p v) 9) C_INT)
  let res := g72Loop ln2 iv lgB (ct, pv) lv.1 (fun row => evalLED row pw cE cD)
    G72_ORBS G72_ROWS_LED (psi0, lv.2 && lm.2)
  (u, p, res.1, res.2)

def coreG72LD (ln2 iv lgB mI : I) (x : J) (ct : Vec Anchor 4) : J × J × J × Bool :=
  let pw := mkPow10 x
  let v := jSub' jOne (jSq x)
  let pv := mkPow10 v
  let lv := logj1 iv v
  let u := evalLD G72_U_LD pw mI
  let p := evalLD G72_P_LD pw mI
  let mass := jSub' jOne (jSq u)
  let lm := logj1 iv mass
  let psi0 := jSub' (jMul mass (jAdd lm.1 (jConst C_INT))) (jMulK (jMulI (jMul p v) 9) C_INT)
  let res := g72Loop ln2 iv lgB (ct, pv) lv.1 (fun row => evalLD row pw mI)
    G72_ORBS G72_ROWS_LD (psi0, lv.2 && lm.2)
  (u, p, res.1, res.2)

def d4Loop {ρ : Type} (ln2 iv lgB : I) (ct : Vec Anchor 4 × Vec J 4) (lv0 lvU : J)
    (eval : ρ → J) : List (Nat × Nat × Nat × Nat × Nat × Nat) → List ρ → J × Bool → J × Bool
  | [], [], acc => acc
  | (_, mult, h0, nU, _, ki) :: os, row :: rs, acc =>
    let ws := vecGet4 ct.2 (h0 * 5 + nU)
    let lws := addScaledJ (addScaledJ jZero lv0 (h0 : Int)) lvU (nU : Int)
    d4Loop ln2 iv lgB ct lv0 lvU eval os rs (addOrb ln2 iv lgB ct.1 ws lws (eval row) mult ki acc)
  | _, _, acc => (acc.1, false)

def coreD4Arm (ln2 iv lgB mI : I) (cEc cDc x0 xU : J) (ct : Vec Anchor 4) :
    J × J × J × J × J × Bool :=
  let pw := mkPow10V0 x0 xU
  let v0 := jSub' jOne (jSq x0); let vU := jSub' jOne (jSq xU)
  let pv := mkPow10V0 v0 vU
  let lv0 := logj1 iv v0; let lvU := logj1 iv vU
  let u := evalArm D4_U_ARM pw mI cEc cDc
  let p0 := evalArm D4_P0_ARM pw mI cEc cDc
  let p1 := evalArm D4_P1_ARM pw mI cEc cDc
  let p4 := evalArm D4_P4_ARM pw mI cEc cDc
  let mass := jSub' jOne (jSq u); let lm := logj1 iv mass
  let piv := jAdd (jAdd (jMul p0 v0) (jMulI (jMul p1 vU) 4)) (jMulI p4 4)
  let psi0 := jSub' (jMul mass (jAdd lm.1 (jConst C_INT))) (jMulK piv C_INT)
  let res := d4Loop ln2 iv lgB (ct, pv) lv0.1 lvU.1 (fun row => evalArm row pw mI cEc cDc)
    D4_ORBS D4_ROWS_ARM (psi0, lv0.2 && lvU.2 && lm.2)
  (u, p0, p1, p4, res.1, res.2)

def coreD4LD (ln2 iv lgB mI : I) (x0 xU : J) (ct : Vec Anchor 4) :
    J × J × J × J × J × Bool :=
  let pw := mkPow10V0 x0 xU
  let v0 := jSub' jOne (jSq x0); let vU := jSub' jOne (jSq xU)
  let pv := mkPow10V0 v0 vU
  let lv0 := logj1 iv v0; let lvU := logj1 iv vU
  let u := evalLD D4_U_LD pw mI
  let p0 := evalLD D4_P0_LD pw mI
  let p1 := evalLD D4_P1_LD pw mI
  let p4 := evalLD D4_P4_LD pw mI
  let mass := jSub' jOne (jSq u); let lm := logj1 iv mass
  let piv := jAdd (jAdd (jMul p0 v0) (jMulI (jMul p1 vU) 4)) (jMulI p4 4)
  let psi0 := jSub' (jMul mass (jAdd lm.1 (jConst C_INT))) (jMulK piv C_INT)
  let res := d4Loop ln2 iv lgB (ct, pv) lv0.1 lvU.1 (fun row => evalLD row pw mI)
    D4_ORBS D4_ROWS_LD (psi0, lv0.2 && lvU.2 && lm.2)
  (u, p0, p1, p4, res.1, res.2)

def zLoop (ln2 iv lgB : I) (ct : Vec Anchor 4 × Vec J 4) (lvb : J) (pw : Vec J 4) (mI : I) :
    List (Nat × Nat × Nat × Nat × Nat × Nat) → List RowLD → J × Bool → J × Bool
  | [], [], acc => acc
  | (_, mult, _, nU, nV, ki) :: os, row :: rs, acc =>
    let sz := nU + nV
    let ws := vecGet4 ct.2 sz
    let lws := addScaledJ jZero lvb (sz : Int)
    zLoop ln2 iv lgB ct lvb pw mI os rs (addOrb ln2 iv lgB ct.1 ws lws (evalLD row pw mI) mult ki acc)
  | _, _, acc => (acc.1, false)

def coreZLD (ln2 iv lgB mI : I) (xb : J) (ct : Vec Anchor 4) : J × J × J × J × J × Bool :=
  let pw := mkPow10 xb
  let vb := jSub' jOne (jSq xb); let pv := mkPow10 vb; let lvb := logj1 iv vb
  let u := evalLD Z_U_ROW pw mI
  let p0 := evalLD Z_P0_ROW pw mI
  let p1 := evalLD Z_P1_ROW pw mI
  let p4 := evalLD Z_P4_ROW pw mI
  let mass := jSub' jOne (jSq u); let lm := logj1 iv mass
  let piv := jAdd p0 (jMulI (jMul (jAdd p1 p4) vb) 4)
  let psi0 := jSub' (jMul mass (jAdd lm.1 (jConst C_INT))) (jMulK piv C_INT)
  let res := zLoop ln2 iv lgB (ct, pv) lvb.1 pw mI D4_ORBS Z_ROWS (psi0, lvb.2 && lm.2)
  (u, p0, p1, p4, res.1, res.2)

private lemma d4Loop_ok_init {ρ : Type} (ln2 iv lgB : I) (ct : Vec Anchor 4 × Vec J 4) (lv0 lvU : J)
    (eval : ρ → J) :
    ∀ (os : List (Nat × Nat × Nat × Nat × Nat × Nat)) (rs : List ρ) (acc : J × Bool),
      (d4Loop ln2 iv lgB ct lv0 lvU eval os rs acc).2 = true → acc.2 = true
  | [], [], acc, h => h
  | [], _ :: _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => Bool.noConfusion h
  | (_, mult, h0, nU, _, ki) :: os, row :: rs, acc, h => by
    have h1 := d4Loop_ok_init ln2 iv lgB ct lv0 lvU eval os rs _ h
    unfold addOrb at h1; simp only [Bool.and_eq_true] at h1; exact h1.1.1

private lemma zLoop_ok_init (ln2 iv lgB : I) (ct : Vec Anchor 4 × Vec J 4) (lvb : J) (pw : Vec J 4) (mI : I) :
    ∀ (os : List (Nat × Nat × Nat × Nat × Nat × Nat)) (rs : List RowLD) (acc : J × Bool),
      (zLoop ln2 iv lgB ct lvb pw mI os rs acc).2 = true → acc.2 = true
  | [], [], acc, h => h
  | [], _ :: _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => Bool.noConfusion h
  | (_, mult, _, nU, nV, ki) :: os, row :: rs, acc, h => by
    have h1 := zLoop_ok_init ln2 iv lgB ct lvb pw mI os rs _ h
    unfold addOrb at h1; simp only [Bool.and_eq_true] at h1; exact h1.1.1

private lemma d4Loop_sound {ρ : Type} {ln2 iv lgB : I} {ct : Vec Anchor 4} {pvj : Vec J 4}
    {lv0j lvUj : J} {mr : ℝ} {x0 xU : ℝ → ℝ} {eval : ρ → J} {fval : Nat → ℝ → ℝ} {chk : Nat → ρ → Bool}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct)
    (hv0_pos : ∀ b, IMem B_INT b → 0 < 1 - x0 b ^ 2)
    (hvU_pos : ∀ b, IMem B_INT b → 0 < 1 - xU b ^ 2)
    (hpv : ∀ d < 10, JMem (vecGet4 pvj d) (fun b => mon10 (1 - x0 b ^ 2) (1 - xU b ^ 2) d))
    (hlv0 : JMem lv0j (fun b => Real.log (1 - x0 b ^ 2) / Real.log 2))
    (hlvU : JMem lvUj (fun b => Real.log (1 - xU b ^ 2) / Real.log 2))
    (heval : ∀ r row, r < 512 → chk r row = true → JMem (eval row) (fval r))
    (os : List (Nat × Nat × Nat × Nat × Nat × Nat)) (rs : List ρ) :
    ∀ (acc : J × Bool) (fa : ℝ → ℝ),
      JMem acc.1 fa →
      (∀ o ∈ os, o.1 < 512 ∧ o.2.2.1 < 2 ∧ o.2.2.2.1 < 5) →
      rs.length = os.length →
      (List.zipWith (fun o row => chk o.1 row) os rs).all id = true →
      (d4Loop ln2 iv lgB (ct, pvj) lv0j lvUj eval os rs acc).2 = true →
      JMem (d4Loop ln2 iv lgB (ct, pvj) lv0j lvUj eval os rs acc).1 (fun b =>
        fa b + (os.map fun o =>
          let w := (1 - x0 b ^ 2) ^ o.2.2.1 * (1 - xU b ^ 2) ^ o.2.2.2.1 * (1 - (0 : ℝ) ^ 2) ^ o.2.2.2.2.1
          let f := fval o.1 b
          (o.2.1 : ℝ) * (w * (entTerm f - f ^ 2 * (Real.log w / Real.log 2)))).sum) := by
  induction os generalizing rs with
  | nil =>
    intro acc fa ha _ hlen _ _; cases rs with | nil => simpa [d4Loop] using ha | cons _ _ => simp at hlen
  | cons o os ih =>
    intro acc fa ha hbnd hlen hzip hok
    cases rs with
    | nil => simp at hlen
    | cons row rs =>
      rcases o with ⟨r, mult, h0, nU, nV, ki⟩
      simp only [d4Loop] at hok ⊢
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hzip
      obtain ⟨hr, hh0, hnU⟩ := hbnd (r, mult, h0, nU, nV, ki) List.mem_cons_self
      dsimp only at hr hh0 hnU
      have hws : JMem (vecGet4 pvj (h0 * 5 + nU))
          (fun b => (1 - x0 b ^ 2) ^ h0 * (1 - xU b ^ 2) ^ nU * (1 - (0 : ℝ) ^ 2) ^ nV) :=
        jMem_congr (hpv (h0 * 5 + nU) (by omega)) (fun b _ => by rw [mon10_idx _ _ hh0 hnU]; simp)
      have hlws : JMem (addScaledJ (addScaledJ jZero lv0j (h0 : Int)) lvUj (nU : Int))
          (fun b => Real.log ((1 - x0 b ^ 2) ^ h0 * (1 - xU b ^ 2) ^ nU * (1 - (0 : ℝ) ^ 2) ^ nV) / Real.log 2) :=
        jMem_congr (addScaledJ_mem (addScaledJ_mem jMem_zero hlv0 (h0 : Int)) hlvU (nU : Int)) (fun b hb => by
          rw [show (1 - x0 b ^ 2) ^ h0 * (1 - xU b ^ 2) ^ nU * (1 - (0 : ℝ) ^ 2) ^ nV =
            (1 - x0 b ^ 2) ^ h0 * (1 - xU b ^ 2) ^ nU by simp,
            Real.log_mul (pow_pos (hv0_pos b hb) _).ne' (pow_pos (hvU_pos b hb) _).ne',
            Real.log_pow, Real.log_pow]
          push_cast; ring)
      have hstep_ok := d4Loop_ok_init ln2 iv lgB (ct, pvj) lv0j lvUj eval os rs _ hok
      have hstep := addOrb_sound hln2 hiv hlgB hct hws hlws (heval r row hr hzip.1) ha hstep_ok
      exact jMem_congr (ih rs _ _ hstep (fun o' ho' => hbnd o' (List.mem_cons_of_mem _ ho'))
        (by simpa using hlen) hzip.2 hok) (fun b _ => by simp only [List.map_cons, List.sum_cons]; ring)

private lemma zLoop_sound {ln2 iv lgB mI : I} {ct : Vec Anchor 4} {pvj pwj : Vec J 4}
    {lvbj : J} {mr : ℝ} {xb : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hm : IMem mI mr)
    (hpw : ∀ d < 10, JMem (vecGet4 pwj d) (fun b => xb b ^ d))
    (hpv : ∀ d < 10, JMem (vecGet4 pvj d) (fun b => (1 - xb b ^ 2) ^ d))
    (hlvb : JMem lvbj (fun b => Real.log (1 - xb b ^ 2) / Real.log 2))
    (os : List (Nat × Nat × Nat × Nat × Nat × Nat)) (rs : List RowLD) :
    ∀ (acc : J × Bool) (fa : ℝ → ℝ),
      JMem acc.1 fa →
      (∀ o ∈ os, o.1 < 512 ∧ o.2.2.2.1 < 5 ∧ o.2.2.2.2.1 < 5) →
      rs.length = os.length →
      (List.zipWith (fun o row => checkRowZ L_VEC D_VEC o.1 row) os rs).all id = true →
      (zLoop ln2 iv lgB (ct, pvj) lvbj pwj mI os rs acc).2 = true →
      JMem (zLoop ln2 iv lgB (ct, pvj) lvbj pwj mI os rs acc).1 (fun b =>
        fa b + (os.map fun o =>
          let w := (1 - (0 : ℝ) ^ 2) ^ o.2.2.1 * (1 - xb b ^ 2) ^ o.2.2.2.1 * (1 - (-xb b) ^ 2) ^ o.2.2.2.2.1
          let f := coreFhat 0 mr 0 0 0 (xb b) (-xb b) (maskToFinset o.1)
          (o.2.1 : ℝ) * (w * (entTerm f - f ^ 2 * (Real.log w / Real.log 2)))).sum) := by
  induction os generalizing rs with
  | nil =>
    intro acc fa ha _ hlen _ _; cases rs with | nil => simpa [zLoop] using ha | cons _ _ => simp at hlen
  | cons o os ih =>
    intro acc fa ha hbnd hlen hzip hok
    cases rs with
    | nil => simp at hlen
    | cons row rs =>
      rcases o with ⟨r, mult, h0, nU, nV, ki⟩
      simp only [zLoop] at hok ⊢
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hzip
      obtain ⟨hr, hnU, hnV⟩ := hbnd (r, mult, h0, nU, nV, ki) List.mem_cons_self
      dsimp only at hr hnU hnV
      have hw_eq : ∀ b : ℝ, (1 - (0 : ℝ) ^ 2) ^ h0 * (1 - xb b ^ 2) ^ nU * (1 - (-xb b) ^ 2) ^ nV =
          (1 - xb b ^ 2) ^ (nU + nV) := fun b => by
        simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, one_mul, neg_sq, pow_add]
      have hws : JMem (vecGet4 pvj (nU + nV))
          (fun b => (1 - (0 : ℝ) ^ 2) ^ h0 * (1 - xb b ^ 2) ^ nU * (1 - (-xb b) ^ 2) ^ nV) :=
        jMem_congr (hpv (nU + nV) (by omega)) (fun b _ => (hw_eq b).symm)
      have hlws : JMem (addScaledJ jZero lvbj ((nU + nV : Nat) : Int))
          (fun b => Real.log ((1 - (0 : ℝ) ^ 2) ^ h0 * (1 - xb b ^ 2) ^ nU * (1 - (-xb b) ^ 2) ^ nV) / Real.log 2) :=
        jMem_congr (addScaledJ_mem jMem_zero hlvb ((nU + nV : Nat) : Int)) (fun b _ => by
          rw [hw_eq, Real.log_pow]; push_cast; ring)
      have hlt : ∀ e ∈ row, e.1 < 10 := by
        have hc := hzip.1; unfold checkRowZ at hc; simp only [Bool.and_eq_true, List.all_eq_true,
          decide_eq_true_eq] at hc
        intro e he; have := hc.1 e he; omega
      have hfs := jMem_congr (evalLD_mem hlt hpw hm) (fun b _ => (rowZ_sound hr hzip.1 mr (xb b)).symm)
      have hstep := addOrb_sound hln2 hiv hlgB hct hws hlws hfs ha
        (zLoop_ok_init ln2 iv lgB (ct, pvj) lvbj pwj mI os rs _ hok)
      exact jMem_congr (ih rs _ _ hstep (fun o' ho' => hbnd o' (List.mem_cons_of_mem _ ho'))
        (by simpa using hlen) hzip.2 hok) (fun b _ => by simp only [List.map_cons, List.sum_cons]; ring)

lemma abs_lt_one_of_one_sub_sq_pos {y : ℝ} (h : 0 < 1 - y ^ 2) : |y| < 1 :=
  (sq_lt_one_iff_abs_lt_one y).mp (by linarith)

noncomputable def psiCoreR (t a x : Fin 9 → ℝ) : ℝ :=
  let K := coreCond t a
  let M := expB x K
  (∑ S ∈ (Finset.univ : Finset (Finset (Fin 9))).erase ∅, entTerm (fhatB x K S)) -
    entH (1 - M ^ 2) - C_REAL * ((∑ i : Fin 9, (1 - (x i) ^ 2) * (fhatB x K {i} / Real.sqrt (1 - (x i) ^ 2))) - 1 + M ^ 2)

private lemma add_list_sum_sub_sub {α : Type} {l : List α} {f g : α → ℝ} {a b c : ℝ}
    (hfg : ∀ x ∈ l, f x = g x) (hab : a = -b - c) :
    a + (l.map f).sum = (l.map g).sum - b - c := by
  rw [congrArg List.sum (List.map_congr_left hfg), hab]; ring

lemma coreG72LED_sound {ln2 iv lgB : I} {cEj cDj xj : J} {ct : Vec Anchor 4}
    {mr : ℝ} {cE cD x : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hcE : JMem cEj cE) (hcD : JMem cDj cD) (hx : JMem xj x)
    (hok : (coreG72LED ln2 iv lgB cEj cDj xj ct).2.2.2 = true) :
    let res := coreG72LED ln2 iv lgB cEj cDj xj ct
    (∀ b, IMem B_INT b → |x b| < 1) ∧
    (∀ b, IMem B_INT b → |coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) ∅| < 1) ∧
    JMem res.1 (fun b => coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) ∅) ∧
    JMem res.2.1 (fun b => coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) {0}) ∧
    JMem res.2.2.1 (fun b => psiCoreR (fun _ => cE b) (fun _ => cD b) (fun _ => x b)) := by
  intro res; dsimp only [res]; unfold coreG72LED at hok ⊢; dsimp only at hok ⊢
  have hinit := g72Loop_ok_init ln2 iv lgB _ _ _ G72_ORBS G72_ROWS_LED _ hok
  simp only [Bool.and_eq_true] at hinit
  have hpw := mkPow10_mem hx
  have hv := jMem_sub' jMem_one (jMem_sq hx)
  have hpv := mkPow10_mem hv
  obtain ⟨hv_pos, hlv⟩ := logj1_sound hiv hv hinit.1
  have hlt : ∀ {row : RowLED} {s : Nat}, checkRowLED L_VEC E_VEC D_VEC s row = true → ∀ e ∈ row, e.1 < 10 := by
    intro row s hc; unfold checkRowLED at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc.1
  have ar := allRows_parts
  have hu : JMem (evalLED G72_U_LED (mkPow10 xj) cEj cDj)
      (fun b => coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) ∅) :=
    jMem_congr (evalLED_mem (hlt ar.1) hpw hcE hcD) (fun b _ => by
      rw [← maskToFinset_0]; exact (rowLED_sound (by omega) ar.1 (cE b) (cD b) (x b)).symm)
  have hp : JMem (evalLED G72_P_LED (mkPow10 xj) cEj cDj)
      (fun b => coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) {0}) :=
    jMem_congr (evalLED_mem (hlt ar.2.1) hpw hcE hcD) (fun b _ => by
      rw [← maskToFinset_1]; exact (rowLED_sound (by omega) ar.2.1 (cE b) (cD b) (x b)).symm)
  have hmass := jMem_sub' jMem_one (jMem_sq hu)
  obtain ⟨hm_pos, hlm⟩ := logj1_sound hiv hmass hinit.2
  have hx1 : ∀ b, IMem B_INT b → |x b| < 1 := fun b hb => abs_lt_one_of_one_sub_sq_pos (hv_pos b hb)
  have hu1 : ∀ b, IMem B_INT b → |coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) ∅| < 1 :=
    fun b hb => abs_lt_one_of_one_sub_sq_pos (hm_pos b hb)
  have hpsi0 := jMem_sub' (jMem_mul hmass (jMem_add hlm (jMem_const iMem_C)))
    (jMem_mulK (jMem_mulI (jMem_mul hp hv) 9) iMem_C)
  have hloop := g72Loop_sound hln2 hiv hlgB hct (mkPow10 (jSub' jOne (jSq xj)))
    (logj1 iv (jSub' jOne (jSq xj))).1 hpv hlv
    (fun r row hr hc => jMem_congr (evalLED_mem (hlt hc) hpw hcE hcD)
      (fun b _ => (rowLED_sound hr hc (cE b) (cD b) (x b)).symm))
    G72_ORBS G72_ROWS_LED (_, _) _ hpsi0
    (fun o ho => let h := g72_orbs_bounds o ho; ⟨h.1, h.2.1⟩) ar.2.2.1 ar.2.2.2.1 hok
  refine ⟨hx1, hu1, hu, hp, jMem_congr hloop (fun b hb => ?_)⟩
  have hvb : ValidBias (bias3 (x b) (x b) (x b)) := fun i => by unfold bias3; split <;> [exact hx1 b hb; (split <;> exact hx1 b hb)]
  have hbx : (fun _ : Fin 9 => x b) = bias3 (x b) (x b) (x b) := by funext i; simp [bias3]
  have hsum_ne := sum_ne_empty_g72 (cE b) (cD b) (hx1 b hb)
  dsimp only at hsum_ne
  unfold psiCoreR; dsimp only
  have hM : expB (fun _ => x b) (coreCond (fun _ => cE b) (fun _ => cD b)) =
      coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) ∅ := by
    rw [coreFhat_empty_eq_expB (cE b) (cD b) 0 0 hvb, ← hbx]; simp
  have hP : ∑ i : Fin 9, (1 - (x b) ^ 2) *
      (fhatB (fun _ => x b) (coreCond (fun _ => cE b) (fun _ => cD b)) {i} / Real.sqrt (1 - (x b) ^ 2)) =
      9 * ((1 - (x b) ^ 2) * coreFhat (cE b) (cD b) 0 0 (x b) (x b) (x b) {0}) := by
    apply sum_fin9_const; intro i; congr 1
    rw [← coreFhat_g72_singleton (cE b) (cD b) (x b) i, coreFhat_single_eq (cE b) (cD b) 0 0 hvb i, ← hbx]; simp
  rw [hsum_ne, hM, hP]
  refine add_list_sum_sub_sub (by rintro ⟨_, _, _, _⟩ _; rfl) ?_
  rw [neg_entH_of_pos (hm_pos b hb)]; push_cast; ring

lemma coreG72LD_sound {ln2 iv lgB mI : I} {xj : J} {ct : Vec Anchor 4} {mr : ℝ} {x : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hm : IMem mI mr) (hx : JMem xj x)
    (hok : (coreG72LD ln2 iv lgB mI xj ct).2.2.2 = true) :
    let res := coreG72LD ln2 iv lgB mI xj ct
    (∀ b, IMem B_INT b → |x b| < 1) ∧
    (∀ b, IMem B_INT b → |coreFhat 0 mr 0 0 (x b) (x b) (x b) ∅| < 1) ∧
    JMem res.1 (fun b => coreFhat 0 mr 0 0 (x b) (x b) (x b) ∅) ∧
    JMem res.2.1 (fun b => coreFhat 0 mr 0 0 (x b) (x b) (x b) {0}) ∧
    JMem res.2.2.1 (fun b => psiCoreR (fun _ => 0) (fun _ => mr) (fun _ => x b)) := by
  intro res; dsimp only [res]; unfold coreG72LD at hok ⊢; dsimp only at hok ⊢
  have hinit := g72Loop_ok_init ln2 iv lgB _ _ _ G72_ORBS G72_ROWS_LD _ hok
  simp only [Bool.and_eq_true] at hinit
  have hpw := mkPow10_mem hx
  have hv := jMem_sub' jMem_one (jMem_sq hx)
  obtain ⟨hv_pos, hlv⟩ := logj1_sound hiv hv hinit.1
  have hlt : ∀ {row : RowLD} {s : Nat}, checkRowLD L_VEC D_VEC s row = true → ∀ e ∈ row, e.1 < 10 := by
    intro row s hc; unfold checkRowLD at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc; exact hc.1
  have ar := allRows_parts.2.2.2.2
  have hu : JMem (evalLD G72_U_LD (mkPow10 xj) mI)
      (fun b => coreFhat 0 mr 0 0 (x b) (x b) (x b) ∅) :=
    jMem_congr (evalLD_mem (hlt ar.1) hpw hm) (fun b _ => by
      rw [← maskToFinset_0]; exact (rowLD_sound (by omega) ar.1 mr (x b)).symm)
  have hp : JMem (evalLD G72_P_LD (mkPow10 xj) mI)
      (fun b => coreFhat 0 mr 0 0 (x b) (x b) (x b) {0}) :=
    jMem_congr (evalLD_mem (hlt ar.2.1) hpw hm) (fun b _ => by
      rw [← maskToFinset_1]; exact (rowLD_sound (by omega) ar.2.1 mr (x b)).symm)
  have hmass := jMem_sub' jMem_one (jMem_sq hu)
  obtain ⟨hm_pos, hlm⟩ := logj1_sound hiv hmass hinit.2
  have hx1 : ∀ b, IMem B_INT b → |x b| < 1 := fun b hb => abs_lt_one_of_one_sub_sq_pos (hv_pos b hb)
  have hpsi0 := jMem_sub' (jMem_mul hmass (jMem_add hlm (jMem_const iMem_C)))
    (jMem_mulK (jMem_mulI (jMem_mul hp hv) 9) iMem_C)
  have hloop := g72Loop_sound hln2 hiv hlgB hct (mkPow10 (jSub' jOne (jSq xj)))
    (logj1 iv (jSub' jOne (jSq xj))).1 (mkPow10_mem hv) hlv
    (fun r row hr hc => jMem_congr (evalLD_mem (hlt hc) hpw hm) (fun b _ => (rowLD_sound hr hc mr (x b)).symm))
    G72_ORBS G72_ROWS_LD (_, _) _ hpsi0
    (fun o ho => let h := g72_orbs_bounds o ho; ⟨h.1, h.2.1⟩) ar.2.2.1 ar.2.2.2.1 hok
  refine ⟨hx1, fun b hb => abs_lt_one_of_one_sub_sq_pos (hm_pos b hb), hu, hp, jMem_congr hloop (fun b hb => ?_)⟩
  have hvb : ValidBias (bias3 (x b) (x b) (x b)) := fun i => by unfold bias3; split <;> [exact hx1 b hb; (split <;> exact hx1 b hb)]
  have hbx : (fun _ : Fin 9 => x b) = bias3 (x b) (x b) (x b) := by funext i; simp [bias3]
  have hsum_ne := sum_ne_empty_g72 0 mr (hx1 b hb); dsimp only at hsum_ne
  unfold psiCoreR; dsimp only
  have hM : expB (fun _ => x b) (coreCond (fun _ => 0) (fun _ => mr)) = coreFhat 0 mr 0 0 (x b) (x b) (x b) ∅ := by
    rw [coreFhat_empty_eq_expB 0 mr 0 0 hvb, ← hbx]; simp
  have hP : ∑ i : Fin 9, (1 - (x b) ^ 2) *
      (fhatB (fun _ => x b) (coreCond (fun _ => 0) (fun _ => mr)) {i} / Real.sqrt (1 - (x b) ^ 2)) =
      9 * ((1 - (x b) ^ 2) * coreFhat 0 mr 0 0 (x b) (x b) (x b) {0}) := by
    apply sum_fin9_const; intro i; congr 1
    rw [← coreFhat_g72_singleton 0 mr (x b) i, coreFhat_single_eq 0 mr 0 0 hvb i, ← hbx]; simp
  rw [hsum_ne, hM, hP]
  refine add_list_sum_sub_sub (by rintro ⟨_, _, _, _⟩ _; rfl) ?_
  rw [neg_entH_of_pos (hm_pos b hb)]; push_cast; ring

lemma coreD4Arm_sound {ln2 iv lgB mI : I} {cEcj cDcj x0j xUj : J} {ct : Vec Anchor 4}
    {mr : ℝ} {cEc cDc x0 xU : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hm : IMem mI mr)
    (hcEc : JMem cEcj cEc) (hcDc : JMem cDcj cDc) (hx0 : JMem x0j x0) (hxU : JMem xUj xU)
    (hok : (coreD4Arm ln2 iv lgB mI cEcj cDcj x0j xUj ct).2.2.2.2.2 = true) :
    let res := coreD4Arm ln2 iv lgB mI cEcj cDcj x0j xUj ct
    (∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1) ∧
    (∀ b, IMem B_INT b → |coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 ∅| < 1) ∧
    JMem res.1 (fun b => coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 ∅) ∧
    JMem res.2.1 (fun b => coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 {0}) ∧
    JMem res.2.2.1 (fun b => coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 {1}) ∧
    JMem res.2.2.2.1 (fun b => coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 {4}) ∧
    JMem res.2.2.2.2.1 (fun b => psiCoreR (fun i => if isV i then cEc b else 0)
      (fun i => mr + if isV i then cDc b else 0) (bias3 (x0 b) (xU b) 0)) := by
  intro res; dsimp only [res]; unfold coreD4Arm at hok ⊢; dsimp only at hok ⊢
  have hinit := d4Loop_ok_init ln2 iv lgB _ _ _ _ D4_ORBS D4_ROWS_ARM _ hok
  simp only [Bool.and_eq_true] at hinit
  have hpw := mkPow10V0_mem hx0 hxU
  have hv0 := jMem_sub' jMem_one (jMem_sq hx0); have hvU := jMem_sub' jMem_one (jMem_sq hxU)
  obtain ⟨hv0_pos, hlv0⟩ := logj1_sound hiv hv0 hinit.1.1
  obtain ⟨hvU_pos, hlvU⟩ := logj1_sound hiv hvU hinit.1.2
  have hlt : ∀ {row : RowArm} {s : Nat}, checkRowArm L_VEC D_VEC EC_VEC DC_VEC s row = true → ∀ e ∈ row, e.1 < 10 := by
    intro row s hc; unfold checkRowArm at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc; exact hc.1
  have ar := allRows_parts.2.2.2.2.2.2.2.2
  have mk := fun {s} {row} (hs : s < 512) (hc : checkRowArm L_VEC D_VEC EC_VEC DC_VEC s row = true) =>
    jMem_congr (evalArm_mem (hlt hc) hpw hm hcEc hcDc)
      (fun b _ => (rowArm_sound hs hc mr (cEc b) (cDc b) (x0 b) (xU b)).symm)
  have hu := by simpa [maskToFinset_0] using mk (by omega) ar.1
  have hp0 := by simpa [maskToFinset_1] using mk (by omega) ar.2.1
  have hp1 := by simpa [maskToFinset_2] using mk (by omega) ar.2.2.1
  have hp4 := by simpa [maskToFinset_16] using mk (by omega) ar.2.2.2.1
  have hmass := jMem_sub' jMem_one (jMem_sq hu)
  obtain ⟨hm_pos, hlm⟩ := logj1_sound hiv hmass hinit.2
  have hbd : ∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1 := fun b hb =>
    ⟨abs_lt_one_of_one_sub_sq_pos (hv0_pos b hb), abs_lt_one_of_one_sub_sq_pos (hvU_pos b hb)⟩
  have hpiv := jMem_add (jMem_add (jMem_mul hp0 hv0) (jMem_mulI (jMem_mul hp1 hvU) 4)) (jMem_mulI hp4 4)
  have hpsi0 := jMem_sub' (jMem_mul hmass (jMem_add hlm (jMem_const iMem_C))) (jMem_mulK hpiv iMem_C)
  have hloop := d4Loop_sound hln2 hiv hlgB hct hv0_pos hvU_pos (mkPow10V0_mem hv0 hvU) hlv0 hlvU
    (fun r row hr hc => mk hr hc) D4_ORBS D4_ROWS_ARM (_, _) _ hpsi0
    (fun o ho => let h := d4_orbs_bounds o ho; ⟨h.1, h.2.1, h.2.2.1⟩) ar.2.2.2.2.1 ar.2.2.2.2.2.1 hok
  refine ⟨hbd, fun b hb => abs_lt_one_of_one_sub_sq_pos (hm_pos b hb), hu, hp0, hp1, hp4,
    jMem_congr hloop (fun b hb => ?_)⟩
  have hvb : ValidBias (bias3 (x0 b) (xU b) 0) := fun i => by
    unfold bias3; split_ifs
    · exact (hbd b hb).1
    · norm_num
    · exact (hbd b hb).2
  have hsum_ne := sum_ne_empty_d4 0 mr (cEc b) (cDc b) (hbd b hb).1 (hbd b hb).2 (by norm_num : |(0 : ℝ)| < 1)
  dsimp only at hsum_ne
  unfold psiCoreR; dsimp only
  have ht_eq : (fun i => if isV i then cEc b else 0) = (fun i => (0 : ℝ) + if isV i then cEc b else 0) := by
    funext i; simp
  rw [ht_eq, hsum_ne, ← coreFhat_empty_eq_expB 0 mr (cEc b) (cDc b) hvb]
  have hP : ∑ i : Fin 9, (1 - bias3 (x0 b) (xU b) 0 i ^ 2) *
      (fhatB (bias3 (x0 b) (xU b) 0) (coreCond (fun j => 0 + if isV j then cEc b else 0)
        (fun j => mr + if isV j then cDc b else 0)) {i} / Real.sqrt (1 - bias3 (x0 b) (xU b) 0 i ^ 2)) =
      (1 - x0 b ^ 2) * coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 {0} +
      4 * ((1 - xU b ^ 2) * coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 {1}) +
      4 * coreFhat 0 mr (cEc b) (cDc b) (x0 b) (xU b) 0 {4} := by
    apply sum_fin9_split3
    · rw [← coreFhat_single_eq 0 mr (cEc b) (cDc b) hvb 0]; simp [bias3]
    · intro i hi0 hiV; rw [← coreFhat_single_eq 0 mr (cEc b) (cDc b) hvb i,
        coreFhat_d4_U _ _ _ _ _ _ _ hi0 hiV]; simp [bias3, hi0, hiV]
    · intro i hiV; rw [← coreFhat_single_eq 0 mr (cEc b) (cDc b) hvb i,
        coreFhat_d4_V _ _ _ _ _ _ _ hiV]
      have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hiV
      simp [bias3, hi0, hiV]
  rw [hP]
  refine add_list_sum_sub_sub (by rintro ⟨_, _, _, _, _, _⟩ _; rfl) ?_
  rw [neg_entH_of_pos (hm_pos b hb)]; push_cast; ring

lemma coreD4LD_sound {ln2 iv lgB mI : I} {x0j xUj : J} {ct : Vec Anchor 4} {mr : ℝ} {x0 xU : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hm : IMem mI mr) (hx0 : JMem x0j x0) (hxU : JMem xUj xU)
    (hok : (coreD4LD ln2 iv lgB mI x0j xUj ct).2.2.2.2.2 = true) :
    let res := coreD4LD ln2 iv lgB mI x0j xUj ct
    (∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1) ∧
    (∀ b, IMem B_INT b → |coreFhat 0 mr 0 0 (x0 b) (xU b) 0 ∅| < 1) ∧
    JMem res.1 (fun b => coreFhat 0 mr 0 0 (x0 b) (xU b) 0 ∅) ∧
    JMem res.2.1 (fun b => coreFhat 0 mr 0 0 (x0 b) (xU b) 0 {0}) ∧
    JMem res.2.2.1 (fun b => coreFhat 0 mr 0 0 (x0 b) (xU b) 0 {1}) ∧
    JMem res.2.2.2.1 (fun b => coreFhat 0 mr 0 0 (x0 b) (xU b) 0 {4}) ∧
    JMem res.2.2.2.2.1 (fun b => psiCoreR (fun _ => 0) (fun _ => mr) (bias3 (x0 b) (xU b) 0)) := by
  intro res; dsimp only [res]; unfold coreD4LD at hok ⊢; dsimp only at hok ⊢
  have hinit := d4Loop_ok_init ln2 iv lgB _ _ _ _ D4_ORBS D4_ROWS_LD _ hok
  simp only [Bool.and_eq_true] at hinit
  have hpw := mkPow10V0_mem hx0 hxU
  have hv0 := jMem_sub' jMem_one (jMem_sq hx0); have hvU := jMem_sub' jMem_one (jMem_sq hxU)
  obtain ⟨hv0_pos, hlv0⟩ := logj1_sound hiv hv0 hinit.1.1
  obtain ⟨hvU_pos, hlvU⟩ := logj1_sound hiv hvU hinit.1.2
  have hlt : ∀ {row : RowLD} {s : Nat}, checkRowLDV0 L_VEC D_VEC s row = true → ∀ e ∈ row, e.1 < 10 := by
    intro row s hc; unfold checkRowLDV0 at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc; exact hc.1
  have ar := allRows_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have mk := fun {s} {row} (hs : s < 512) (hc : checkRowLDV0 L_VEC D_VEC s row = true) =>
    jMem_congr (evalLD_mem (hlt hc) hpw hm) (fun b _ => (rowLDV0_sound hs hc mr (x0 b) (xU b)).symm)
  have hu := by simpa [maskToFinset_0] using mk (by omega) ar.1
  have hp0 := by simpa [maskToFinset_1] using mk (by omega) ar.2.1
  have hp1 := by simpa [maskToFinset_2] using mk (by omega) ar.2.2.1
  have hp4 := by simpa [maskToFinset_16] using mk (by omega) ar.2.2.2.1
  have hmass := jMem_sub' jMem_one (jMem_sq hu)
  obtain ⟨hm_pos, hlm⟩ := logj1_sound hiv hmass hinit.2
  have hbd : ∀ b, IMem B_INT b → |x0 b| < 1 ∧ |xU b| < 1 := fun b hb =>
    ⟨abs_lt_one_of_one_sub_sq_pos (hv0_pos b hb), abs_lt_one_of_one_sub_sq_pos (hvU_pos b hb)⟩
  have hpiv := jMem_add (jMem_add (jMem_mul hp0 hv0) (jMem_mulI (jMem_mul hp1 hvU) 4)) (jMem_mulI hp4 4)
  have hpsi0 := jMem_sub' (jMem_mul hmass (jMem_add hlm (jMem_const iMem_C))) (jMem_mulK hpiv iMem_C)
  have hloop := d4Loop_sound hln2 hiv hlgB hct hv0_pos hvU_pos (mkPow10V0_mem hv0 hvU) hlv0 hlvU
    (fun r row hr hc => mk hr hc) D4_ORBS D4_ROWS_LD (_, _) _ hpsi0
    (fun o ho => let h := d4_orbs_bounds o ho; ⟨h.1, h.2.1, h.2.2.1⟩) ar.2.2.2.2.1 ar.2.2.2.2.2.1 hok
  refine ⟨hbd, fun b hb => abs_lt_one_of_one_sub_sq_pos (hm_pos b hb), hu, hp0, hp1, hp4,
    jMem_congr hloop (fun b hb => ?_)⟩
  have hvb : ValidBias (bias3 (x0 b) (xU b) 0) := fun i => by
    unfold bias3; split_ifs
    · exact (hbd b hb).1
    · norm_num
    · exact (hbd b hb).2
  have hsum_ne := sum_ne_empty_d4 0 mr 0 0 (hbd b hb).1 (hbd b hb).2 (by norm_num : |(0 : ℝ)| < 1)
  dsimp only at hsum_ne
  unfold psiCoreR; dsimp only
  have hK : coreCond (fun _ => (0 : ℝ)) (fun _ => mr) =
      coreCond (fun i => 0 + if isV i then (0 : ℝ) else 0) (fun i => mr + if isV i then (0 : ℝ) else 0) := by
    simp
  rw [hK, hsum_ne, ← coreFhat_empty_eq_expB 0 mr 0 0 hvb]
  have hP : ∑ i : Fin 9, (1 - bias3 (x0 b) (xU b) 0 i ^ 2) *
      (fhatB (bias3 (x0 b) (xU b) 0) (coreCond (fun j => 0 + if isV j then (0 : ℝ) else 0)
        (fun j => mr + if isV j then (0 : ℝ) else 0)) {i} / Real.sqrt (1 - bias3 (x0 b) (xU b) 0 i ^ 2)) =
      (1 - x0 b ^ 2) * coreFhat 0 mr 0 0 (x0 b) (xU b) 0 {0} +
      4 * ((1 - xU b ^ 2) * coreFhat 0 mr 0 0 (x0 b) (xU b) 0 {1}) +
      4 * coreFhat 0 mr 0 0 (x0 b) (xU b) 0 {4} := by
    apply sum_fin9_split3
    · rw [← coreFhat_single_eq 0 mr 0 0 hvb 0]; simp [bias3]
    · intro i hi0 hiV; rw [← coreFhat_single_eq 0 mr 0 0 hvb i,
        coreFhat_d4_U _ _ _ _ _ _ _ hi0 hiV]; simp [bias3, hi0, hiV]
    · intro i hiV; rw [← coreFhat_single_eq 0 mr 0 0 hvb i,
        coreFhat_d4_V _ _ _ _ _ _ _ hiV]
      have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hiV
      simp [bias3, hi0, hiV]
  rw [hP]
  refine add_list_sum_sub_sub (by rintro ⟨_, _, _, _, _, _⟩ _; rfl) ?_
  rw [neg_entH_of_pos (hm_pos b hb)]; push_cast; ring

lemma coreZLD_sound {ln2 iv lgB mI : I} {xbj : J} {ct : Vec Anchor 4} {mr : ℝ} {xb : ℝ → ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hlgB : ∀ b, IMem B_INT b → IMem lgB (Real.log b / Real.log 2))
    (hct : CtOk mr ct) (hm : IMem mI mr) (hxb : JMem xbj xb)
    (hok : (coreZLD ln2 iv lgB mI xbj ct).2.2.2.2.2 = true) :
    let res := coreZLD ln2 iv lgB mI xbj ct
    (∀ b, IMem B_INT b → |xb b| < 1) ∧
    (∀ b, coreFhat 0 mr 0 0 0 (xb b) (-xb b) ∅ = 0) ∧
    JMem res.2.1 (fun b => coreFhat 0 mr 0 0 0 (xb b) (-xb b) {0}) ∧
    JMem res.2.2.1 (fun b => coreFhat 0 mr 0 0 0 (xb b) (-xb b) {1}) ∧
    JMem res.2.2.2.1 (fun b => coreFhat 0 mr 0 0 0 (xb b) (-xb b) {4}) ∧
    JMem res.2.2.2.2.1 (fun b => psiCoreR (fun _ => 0) (fun _ => mr) (bias3 0 (xb b) (-xb b))) := by
  intro res; dsimp only [res]; unfold coreZLD at hok ⊢; dsimp only at hok ⊢
  have hinit := zLoop_ok_init ln2 iv lgB _ _ _ mI D4_ORBS Z_ROWS _ hok
  simp only [Bool.and_eq_true] at hinit
  have hpw := mkPow10_mem hxb
  have hvbj := jMem_sub' jMem_one (jMem_sq hxb)
  obtain ⟨hvb_pos, hlvb⟩ := logj1_sound hiv hvbj hinit.1
  have hlt : ∀ {row : RowLD} {s : Nat}, checkRowZ L_VEC D_VEC s row = true → ∀ e ∈ row, e.1 < 10 := by
    intro row s hc; unfold checkRowZ at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    intro e he; have := hc.1 e he; omega
  have ar := allRows_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have mk := fun {s} {row} (hs : s < 512) (hc : checkRowZ L_VEC D_VEC s row = true) =>
    jMem_congr (evalLD_mem (hlt hc) hpw hm) (fun b _ => (rowZ_sound hs hc mr (xb b)).symm)
  have hu := by simpa [maskToFinset_0] using mk (by omega) ar.1
  have hu0 : ∀ b, coreFhat 0 mr 0 0 0 (xb b) (-xb b) ∅ = 0 := fun b => by
    rw [← maskToFinset_0, rowZ_sound (by omega) ar.1 mr (xb b)]; simp [Z_U_ROW]
  have hp0 := by simpa [maskToFinset_1] using mk (by omega) ar.2.1
  have hp1 := by simpa [maskToFinset_2] using mk (by omega) ar.2.2.1
  have hp4 := by simpa [maskToFinset_16] using mk (by omega) ar.2.2.2.1
  have hmass := jMem_sub' jMem_one (jMem_sq hu)
  obtain ⟨hm_pos, hlm⟩ := logj1_sound hiv hmass hinit.2
  have hbd : ∀ b, IMem B_INT b → |xb b| < 1 := fun b hb => abs_lt_one_of_one_sub_sq_pos (hvb_pos b hb)
  have hpiv := jMem_add hp0 (jMem_mulI (jMem_mul (jMem_add hp1 hp4) hvbj) 4)
  have hpsi0 := jMem_sub' (jMem_mul hmass (jMem_add hlm (jMem_const iMem_C))) (jMem_mulK hpiv iMem_C)
  have hloop := zLoop_sound hln2 hiv hlgB hct hm hpw (mkPow10_mem hvbj) hlvb
    D4_ORBS Z_ROWS (_, _) _ hpsi0
    (fun o ho => let h := d4_orbs_bounds o ho; ⟨h.1, h.2.2.1, h.2.2.2.1⟩) ar.2.2.2.2.1 ar.2.2.2.2.2 hok
  refine ⟨hbd, hu0, hp0, hp1, hp4, jMem_congr hloop (fun b hb => ?_)⟩
  have hvb : ValidBias (bias3 0 (xb b) (-xb b)) := fun i => by
    unfold bias3; split_ifs
    · norm_num
    · rw [abs_neg]; exact hbd b hb
    · exact hbd b hb
  have hsum_ne := sum_ne_empty_d4 0 mr 0 0 (by norm_num : |(0 : ℝ)| < 1) (hbd b hb) (by rw [abs_neg]; exact hbd b hb)
  dsimp only at hsum_ne
  unfold psiCoreR; dsimp only
  have hK : coreCond (fun _ => (0 : ℝ)) (fun _ => mr) =
      coreCond (fun i => 0 + if isV i then (0 : ℝ) else 0) (fun i => mr + if isV i then (0 : ℝ) else 0) := by
    simp
  rw [hK, hsum_ne, ← coreFhat_empty_eq_expB 0 mr 0 0 hvb]
  have hP : ∑ i : Fin 9, (1 - bias3 0 (xb b) (-xb b) i ^ 2) *
      (fhatB (bias3 0 (xb b) (-xb b)) (coreCond (fun j => 0 + if isV j then (0 : ℝ) else 0)
        (fun j => mr + if isV j then (0 : ℝ) else 0)) {i} / Real.sqrt (1 - bias3 0 (xb b) (-xb b) i ^ 2)) =
      coreFhat 0 mr 0 0 0 (xb b) (-xb b) {0} +
      4 * ((1 - xb b ^ 2) * coreFhat 0 mr 0 0 0 (xb b) (-xb b) {1}) +
      4 * ((1 - xb b ^ 2) * coreFhat 0 mr 0 0 0 (xb b) (-xb b) {4}) := by
    apply sum_fin9_split3
    · rw [← coreFhat_single_eq 0 mr 0 0 hvb 0]; simp [bias3]
    · intro i hi0 hiV; rw [← coreFhat_single_eq 0 mr 0 0 hvb i,
        coreFhat_d4_U _ _ _ _ _ _ _ hi0 hiV]; simp [bias3, hi0, hiV]
    · intro i hiV; rw [← coreFhat_single_eq 0 mr 0 0 hvb i,
        coreFhat_d4_V _ _ _ _ _ _ _ hiV]
      have hi0 : i ≠ 0 := fun h => by subst h; simp [isV] at hiV
      simp [bias3, hi0, hiV]
  rw [hP]
  refine add_list_sum_sub_sub (by rintro ⟨_, _, _, _, _, _⟩ _; rfl) ?_
  rw [neg_entH_of_pos (hm_pos b hb)]; push_cast; ring


abbrev BaseData := I × I × I × I × I × Vec Anchor 4

def dfltAnc : Anchor := (iZero, iZero, iZero, iZero)

def mkCtbl (ln2 iv m : I) : Vec Anchor 4 × Bool :=
  let rec go : List (Int × Int) → List Anchor × Bool
    | [] => ([], true)
    | (kl, kd) :: rest =>
      let c0 := iAbs (iMul Q_INT (iAdd (iExact kl) (iMulI m kd)))
      let a := mkAnchor ln2 iv c0 34 1
      let r := go rest
      (a.1 :: r.1, a.2 && r.2)
  let r := go PAIR_KEYS
  (Vec.ofList dfltAnc 4 r.1, r.2)

lemma mkCtbl_sound {ln2 iv m : I} {mr : ℝ}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hm : IMem m mr) (hok : (mkCtbl ln2 iv m).2 = true) :
    CtOk mr (mkCtbl ln2 iv m).1 := by
  have hgo : ∀ (pks : List (Int × Int)) (ki : Nat), ki < pks.length →
      (mkCtbl.go ln2 iv m pks).2 = true →
      let a := (mkCtbl.go ln2 iv m pks).1.getD ki dfltAnc
      let pk := pks.getD ki (0, 0)
      AnchorOk a ∧ IMem a.1 (|((pk.1 : ℝ) + mr * (pk.2 : ℝ)) / 256|) := by
    intro pks; induction pks with
    | nil => intro ki h; simp at h
    | cons pk rest ih =>
      intro ki hki hg; rcases pk with ⟨kl, kd⟩
      simp only [mkCtbl.go, Bool.and_eq_true] at hg ⊢
      cases ki with
      | zero =>
        simp only [List.getD_cons_zero]
        refine ⟨mkAnchor_sound hln2 hiv tail34_ok hg.1, ?_⟩
        have hc := iMem_abs (iMem_mul iMem_Q (iMem_add (iMem_exact kl) (iMem_mulI hm kd)))
        rw [show (1 : ℝ) / 256 * ((kl : ℝ) + mr * (kd : ℝ)) =
          ((kl : ℝ) + mr * (kd : ℝ)) / 256 by ring] at hc
        unfold mkAnchor; exact hc
      | succ ki' =>
        simp only [List.getD_cons_succ]
        exact ih ki' (by simpa using hki) hg.2
  intro ki hki
  have hlen : PAIR_KEYS.length = 12 := by decide
  have hvg : vecGet4 (Vec.ofList dfltAnc 4 (mkCtbl.go ln2 iv m PAIR_KEYS).1) ki =
      (mkCtbl.go ln2 iv m PAIR_KEYS).1.getD ki dfltAnc := by
    rw [show vecGet4 (Vec.ofList dfltAnc 4 (mkCtbl.go ln2 iv m PAIR_KEYS).1) ki =
      Vec.get (Vec.ofList dfltAnc 4 (mkCtbl.go ln2 iv m PAIR_KEYS).1) ki from by
      match ki with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
      | _ + 12 => omega]
    exact vecOfList_get dfltAnc 4 _ (by omega)
  unfold mkCtbl at hok ⊢; dsimp only at hok ⊢
  rw [hvg]
  exact hgo PAIR_KEYS ki (by omega) hok

def baseStep (ln2 iv m fr : I) : BaseData × I × I × Bool :=
  let ct := mkCtbl ln2 iv m
  let h0 := G72_ORBS.foldl (fun acc o =>
    if o.2.2.2 < 12 then iAdd acc (iMulI (vecGet4 ct.1 o.2.2.2).2.2.1 (o.2.1 : Int)) else acc) iZero
  let p := iMul Q_INT (iAdd (iExact 57) m)
  let hmR := if m == iZero then (iZero, true) else let a := mkAnchor ln2 iv m 34 1; (a.1.2.2.1, a.2)
  let fw := iAdd (iSub' (iAdd h0 (iMulI Q_INT 144)) (iMulI (iMul C_INT Q_INT) 266))
    (iMul (iMulI Q_INT 9) (iSub' (iSub' fr hmR.1) (iMulI (iSq m) 16)))
  let p2 := iSq p; let p3 := iMul p2 p
  let m' := iSq p2
  let fr' := iMul (iAdd (iAdd (iAdd iOne p) p2) p3) fw
  ((m, p, fr, fw, hmR.1, ct.1), m', fr', ct.2 && hmR.2)

def BaseOk (j : Nat) (bd : BaseData) : Prop :=
  IMem bd.1 (baseR j).m ∧
  IMem bd.2.1 (baseW j).m ∧
  IMem bd.2.2.1 ((baseR j).psi0 C_REAL) ∧
  IMem bd.2.2.2.1 ((baseW j).psi0 C_REAL) ∧
  IMem bd.2.2.2.2.1 (entTerm (baseR j).m) ∧
  CtOk (baseR j).m bd.2.2.2.2.2

lemma baseStep_sound {ln2 iv m fr : I} {j : Nat}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hm : IMem m (baseR j).m) (hfr : IMem fr ((baseR j).psi0 C_REAL))
    (hok : (baseStep ln2 iv m fr).2.2.2 = true) :
    BaseOk j (baseStep ln2 iv m fr).1 ∧
    IMem (baseStep ln2 iv m fr).2.1 (baseR (j + 1)).m ∧
    IMem (baseStep ln2 iv m fr).2.2.1 ((baseR (j + 1)).psi0 C_REAL) := by
  unfold baseStep at hok ⊢; dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hct := mkCtbl_sound hln2 hiv hm hok.1
  have hH0 : IMem (G72_ORBS.foldl (fun acc o =>
      if o.2.2.2 < 12 then iAdd acc (iMulI (vecGet4 (mkCtbl ln2 iv m).1 o.2.2.2).2.2.1 (o.2.1 : Int)) else acc) iZero)
      (G72_ORBS.map fun (r, mult, _, _) =>
        (mult : ℝ) * entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256)).sum := by
    have hp := pairKeysCheck_ok; unfold pairKeysCheck at hp; dsimp only at hp
    simp only [Bool.and_eq_true, List.all_eq_true] at hp
    have haux : ∀ (os : List (Nat × Nat × Nat × Nat)) (acc : I) (r0 : ℝ),
        IMem acc r0 →
        (∀ o ∈ os, let l := Vec.get L_VEC o.1; let d := Vec.get D_VEC o.1;
          (if o.2.2.2 == 12 then l == 0 && d == 0
           else decide (o.2.2.2 < 12) &&
             let pk := PAIR_KEYS.getD o.2.2.2 (0, 0)
             (l == pk.1 && d == pk.2) || (l == -pk.1 && d == -pk.2)) = true) →
        IMem (os.foldl (fun acc o =>
          if o.2.2.2 < 12 then iAdd acc (iMulI (vecGet4 (mkCtbl ln2 iv m).1 o.2.2.2).2.2.1 (o.2.1 : Int)) else acc) acc)
          (r0 + (os.map fun (r, mult, _, _) =>
            (mult : ℝ) * entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256)).sum) := by
      intro os; induction os with
      | nil => intro acc r0 ha _; simpa using ha
      | cons o os ih =>
        intro acc r0 ha hok'
        rcases o with ⟨r, mult, sz, ki⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have ho := hok' (r, mult, sz, ki) List.mem_cons_self; dsimp only at ho
        have hstep : IMem (if ki < 12 then iAdd acc (iMulI (vecGet4 (mkCtbl ln2 iv m).1 ki).2.2.1 (mult : Int)) else acc)
            (r0 + (mult : ℝ) * entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256)) := by
          by_cases h12 : ki = 12
          · subst h12; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ho
            have hnot : ¬ (12 < 12) := by omega
            simp only [hnot, ↓reduceIte, ho.1, ho.2, Int.cast_zero, mul_zero, add_zero, zero_div, entTerm_zero']
            exact ha
          · simp only [beq_false_of_ne h12, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ho
            simp only [ho.1, ↓reduceIte]
            obtain ⟨hanc, hmem⟩ := hct ki ho.1
            have hent := (hanc.2 _ hmem).2.2.1
            have heq : entTerm |(((PAIR_KEYS.getD ki (0, 0)).1 : ℝ) + (baseR j).m * (PAIR_KEYS.getD ki (0, 0)).2) / 256| =
                entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256) := by
              have hval : |(((PAIR_KEYS.getD ki (0, 0)).1 : ℝ) + (baseR j).m * (PAIR_KEYS.getD ki (0, 0)).2) / 256| =
                  |(((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256| := by
                rcases ho.2 with ⟨hl, hd⟩ | ⟨hl, hd⟩
                · rw [hl, hd]
                · rw [hl, hd]; push_cast
                  rw [show (-((PAIR_KEYS.getD ki (0, 0)).1 : ℝ) + (baseR j).m * -(PAIR_KEYS.getD ki (0, 0)).2) / 256 =
                    -((((PAIR_KEYS.getD ki (0, 0)).1 : ℝ) + (baseR j).m * (PAIR_KEYS.getD ki (0, 0)).2) / 256) by ring, abs_neg]
              rw [hval]; rcases le_total 0 ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256) with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_nonpos h, entTerm_even]
            rw [heq] at hent
            have hadd := iMem_add ha (iMem_mulI hent (mult : Int))
            rwa [show r0 + entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256) * ((mult : Int) : ℝ) =
              r0 + (mult : ℝ) * entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256) by push_cast; ring] at hadd
        rw [← add_assoc]
        exact ih _ _ hstep (fun o' ho' => hok' o' (List.mem_cons_of_mem _ ho'))
    have h0 := haux G72_ORBS iZero 0 iMem_zero (fun o ho => hp.1.2 o ho)
    rwa [zero_add] at h0
  have hhm : IMem (if m == iZero then (iZero, true) else ((mkAnchor ln2 iv m 34 1).1.2.2.1, (mkAnchor ln2 iv m 34 1).2)).1
      (entTerm (baseR j).m) := by
    by_cases hz : m = iZero
    · simp only [beq_iff_eq.mpr hz, ↓reduceIte, iMem_eq_zero (hz ▸ hm), entTerm_zero']; exact iMem_zero
    · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      exact ((mkAnchor_sound hln2 hiv tail34_ok hok.2).2 _ (by simpa [mkAnchor] using hm)).2.2.1
  have hspec := (baseR j).agWrap_spec C_REAL; dsimp only at hspec
  have hpm : IMem (iMul Q_INT (iAdd (iExact 57) m)) (baseW j).m := by
    change IMem _ (baseR j).agWrap.m; rw [hspec.1]
    have h := iMem_mul iMem_Q (iMem_add (iMem_exact 57) hm)
    rwa [show (1 : ℝ) / 256 * (((57 : Int) : ℝ) + (baseR j).m) = (57 + (baseR j).m) / 256 by push_cast; ring] at h
  have hfw := iMem_add (iMem_sub (iMem_add hH0 (iMem_mulI iMem_Q 144)) (iMem_mulI (iMem_mul iMem_C iMem_Q) 266))
    (iMem_mul (iMem_mulI iMem_Q 9) (iMem_sub (iMem_sub hfr hhm) (iMem_mulI (iMem_sq hm) 16)))
  have hfw_eq : ((G72_ORBS.map fun (r, mult, _, _) =>
      (mult : ℝ) * entTerm ((((Vec.get L_VEC r : Int) : ℝ) + (baseR j).m * ((Vec.get D_VEC r : Int) : ℝ)) / 256)).sum +
      (1 : ℝ) / 256 * ((144 : Int) : ℝ) - C_REAL * ((1 : ℝ) / 256) * ((266 : Int) : ℝ)) +
      (1 : ℝ) / 256 * ((9 : Int) : ℝ) * ((SelfDualMarked.psi0 C_REAL (baseR j) - entTerm (baseR j).m) - (baseR j).m ^ 2 * ((16 : Int) : ℝ)) =
      (baseW j).psi0 C_REAL := by
    change _ = (baseR j).agWrap.psi0 C_REAL; rw [hspec.2, base_H0_g72]
    have hsm : ∀ (l : List (Nat × Nat × Nat × Nat)) (f g : Nat × Nat × Nat × Nat → ℝ) (x y : ℝ),
        (∀ o ∈ l, f o = g o) → x = y → (l.map f).sum + x = (l.map g).sum + y := by
      intro l f g x y hfg hxy; rw [congrArg List.sum (List.map_congr_left hfg), hxy]
    simp only [sub_eq_add_neg, add_assoc]
    exact hsm _ _ _ _ _ (by rintro ⟨_, _, _, _⟩ _; rfl) (by push_cast; ring)
  rw [hfw_eq] at hfw
  have hsucc := baseR_succ_spec C_REAL j
  have hp2 := iMem_sq hpm; have hp3 := iMem_mul hp2 hpm
  refine ⟨?_, ?_, ?_⟩
  · unfold BaseOk; dsimp only; exact ⟨hm, hpm, hfr, hfw, hhm, hct⟩
  · rw [hsucc.1]; convert iMem_sq hp2 using 1; ring
  · rw [hsucc.2]; convert iMem_mul (iMem_add (iMem_add (iMem_add iMem_one hpm) hp2) hp3) hfw using 1; ring

def plainStep (bd : BaseData) (x e : J) : J × Bool :=
  let ok := decide ((iAbs (jVal B_INT x)).2 ≤ XMAX_INT.1)
  let c0 := iSub' (iSub' bd.2.2.1 (iMul C_INT (iSub' iOne bd.1))) bd.2.2.2.2.1
  (jAdd (jSub' (jConst c0) (jMulK (jSq x) PEN_INT)) (jMulK e (iSub' iOne (iSq bd.1))), ok)

def BaseEq4Ok (R : SelfDualMarked) : Prop :=
  R.m < 1 ∧ (24 : ℝ) / 10000 ≤ R.m ∧
  R.m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) ≤ (1 : ℝ) / 30

lemma plainStep_sound {j : Nat} {bd : BaseData} {xj ej : J} {x e : ℝ → ℝ}
    (hbd : BaseOk j bd) (heq4 : BaseEq4Ok (baseR j)) (hx : JMem xj x) (he : JMem ej e)
    (hok : (plainStep bd xj ej).2 = true) :
    (∀ b, IMem B_INT b → |x b| ≤ 1 / 1000) ∧
    JGe (plainStep bd xj ej).1 (fun b =>
      privTerm C_REAL ((baseR j).m * x b) (baseR j).m
        (psiB C_REAL (Option.elim' (x b) (fun _ : (baseR j).β => (0 : ℝ))) (baseR j).B) (x b) (e b)) := by
  unfold plainStep at hok ⊢; dsimp only at hok ⊢
  simp only [decide_eq_true_eq] at hok
  have hxb : ∀ b, IMem B_INT b → |x b| ≤ 1 / 1000 := fun b hb =>
    iMem_le_of_hi_le_lo (iMem_abs (jVal_mem hx hb)) iMem_XMAX hok
  have hc0 := iMem_sub (iMem_sub hbd.2.2.1 (iMem_mul iMem_C (iMem_sub iMem_one hbd.1))) hbd.2.2.2.2.1
  have hmem := jMem_add (jMem_sub' (jMem_const hc0) (jMem_mulK (jMem_sq hx) iMem_PEN))
    (jMem_mulK he (iMem_sub iMem_one (iMem_sq hbd.1)))
  refine ⟨hxb, jGe_mono (jGe_of_jMem hmem) (fun b hb => ?_)⟩
  have h4 := (baseR j).eq4_bound C_REAL (x := x b) (eStar := e b) heq4.1 heq4.2.1 (hxb b hb) heq4.2.2
  dsimp only at h4
  exact le_trans (le_of_eq (by unfold PEN_R; ring)) h4

def privStep (iv : I) (z a : J) (anc : Anchor) (psi x e : J) : J × Bool :=
  let v := jSub' jOne (jSq x); let g := jSub' jOne (jSq z)
  let lv := logj1 iv v; let lg := logj1 iv g
  let ha := hjNear iv anc a
  let r0 := jSub' psi (jMul g lg.1)
  let r1 := jSub' r0 (jMul v (jSub' ha.1 (jMul (jSq a) lv.1)))
  let r2 := jSub' r1 (jMulK (jSub' g (jMul v a)) C_INT)
  (jAdd r2 (jMul (jSub' g (jMul v (jSq a))) e), lv.2 && lg.2 && ha.2)

lemma privStep_sound {iv : I} {zj aj psij xj ej : J} {anc : Anchor}
    {z a psi x e : ℝ → ℝ}
    (hiv : IMem iv (Real.log 2)⁻¹) (hanc : AnchorOk anc) (hne : anc.1.1 ≤ anc.1.2)
    (hz : JMem zj z) (ha : JMem aj a) (hpsi : JGe psij psi) (hx : JMem xj x) (he : JMem ej e)
    (hok : (privStep iv zj aj anc psij xj ej).2 = true) :
    JGe (privStep iv zj aj anc psij xj ej).1 (fun b =>
      privTerm C_REAL (z b) (a b) (psi b) (x b) (e b)) := by
  unfold privStep at hok ⊢; dsimp only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hv := jMem_sub' jMem_one (jMem_sq hx); have hg := jMem_sub' jMem_one (jMem_sq hz)
  obtain ⟨hv_pos, hlv⟩ := logj1_sound hiv hv hok.1.1
  obtain ⟨hg_pos, hlg⟩ := logj1_sound hiv hg hok.1.2
  have hha := hjNear_sound hiv hanc hne ha hok.2
  have hr0 := jGe_sub_mem hpsi (jMem_mul hg hlg)
  have hr1 := jGe_sub_mem hr0 (jMem_mul hv (jMem_sub' hha (jMem_mul (jMem_sq ha) hlv)))
  have hr2 := jGe_sub_mem hr1 (jMem_mulK (jMem_sub' hg (jMem_mul hv ha)) iMem_C)
  have hr3 := jGe_add_mem hr2 (jMem_mul (jMem_sub' hg (jMem_mul hv (jMem_sq ha))) he)
  exact jGe_mono hr3 (fun b hb => le_of_eq (by
    unfold privTerm; dsimp only
    rw [entH_var_mul_sq (hv_pos b hb) (a b)]
    simp only [entH, (hg_pos b hb).ne', ↓reduceIte]; ring))

def simpleV0 (ln2 iv lgB : I) (bd : BaseData) (x0 xU : J) : J × J × J × J × J × Bool :=
  let c := coreD4LD ln2 iv lgB bd.1 x0 xU bd.2.2.2.2.2
  let e0 := edge0 iv xU jZero; let e1 := edge1 iv x0 xU jZero; let e4 := edge4 iv x0 xU jZero
  let pl0 := plainStep bd x0 e0.2.1
  let pl1 := plainStep bd xU e1.2.1
  let pl4 := plainStep bd jZero e4.2.1
  let psi := jAdd (jAdd (jAdd c.2.2.2.2.1 (jMul e0.1 pl0.1)) (jMulI (jMul e1.1 pl1.1) 4))
    (jMulI (jMul e4.1 pl4.1) 4)
  (c.1, c.2.1, c.2.2.1, c.2.2.2.1, psi, c.2.2.2.2.2 && e0.2.2 && e1.2.2 && e4.2.2 && pl0.2 && pl1.2 && pl4.2)

abbrev Env := I × I × I × BaseData × BaseData × I × Vec Anchor 4 × Anchor × Anchor ×
  J × J × J × J × J
abbrev State := J × I × J

def beqVec {α : Type} (eq : α → α → Bool) : {d : Nat} → Vec α d → Vec α d → Bool
  | 0, a, b => eq a b
  | _ + 1, a, b => beqVec eq a.1 b.1 && beqVec eq a.2 b.2

lemma beqVec_eq {α : Type} {eq : α → α → Bool} (heq : ∀ x y, eq x y = true → x = y) :
    {d : Nat} → ∀ {a b : Vec α d}, beqVec eq a b = true → a = b
  | 0, _, _, h => heq _ _ h
  | _ + 1, _, _, h => by
    simp only [beqVec, Bool.and_eq_true] at h
    exact Prod.ext (beqVec_eq heq h.1) (beqVec_eq heq h.2)

def beqBaseData : BaseData → BaseData → Bool
  | (a1, a2, a3, a4, a5, a6), (b1, b2, b3, b4, b5, b6) =>
    a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 && a5 == b5 && beqVec (fun x y : Anchor => x == y) a6 b6

lemma beqBaseData_eq : ∀ {a b : BaseData}, beqBaseData a b = true → a = b
  | (_, _, _, _, _, _), (_, _, _, _, _, _), h => by
    simp only [beqBaseData, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h6⟩
    rw [beqVec_eq (fun _ _ => beq_iff_eq.mp) h6]

def beqEnv : Env → Env → Bool
  | (a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14),
    (b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14) =>
    a1 == b1 && a2 == b2 && a3 == b3 && beqBaseData a4 b4 && beqBaseData a5 b5 &&
    a6 == b6 && beqVec (fun x y : Anchor => x == y) a7 b7 && a8 == b8 && a9 == b9 &&
    a10 == b10 && a11 == b11 && a12 == b12 && a13 == b13 && a14 == b14

lemma beqEnv_eq : ∀ {a b : Env}, beqEnv a b = true → a = b
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _), (_, _, _, _, _, _, _, _, _, _, _, _, _, _), h => by
    simp only [beqEnv, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩, h5⟩, rfl⟩, h7⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [beqBaseData_eq h4, beqBaseData_eq h5, beqVec_eq (fun _ _ => beq_iff_eq.mp) h7]

def stateSub (a b : State) : Bool :=
  jSub a.1 b.1 && iSub a.2.1 b.2.1 && jSub a.2.2 b.2.2

def checkBaseEq4 (ln2 iv m : I) : Bool :=
  let r24 := iRat 24 10000
  let lg21 := logAtI ln2 (iExact 21) 34 1
  lg21.2 && decide (r24.2 ≤ m.1) && decide (m.2 < SCALE) &&
    decide ((iMulI (iMul m (iAdd (iMulI iv 3) (iMulI lg21.1 2))) 30).2 ≤ SCALE)

lemma checkBaseEq4_sound {ln2 iv m : I} {R : SelfDualMarked}
    (hln2 : IMem ln2 (Real.log 2)) (hiv : IMem iv (Real.log 2)⁻¹)
    (hm : IMem m R.m) (hok : checkBaseEq4 ln2 iv m = true) : BaseEq4Ok R := by
  unfold checkBaseEq4 at hok; dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨_, hlg21⟩ := logAtI_sound hln2 tail34_ok (iMem_exact 21) hok.1.1.1
  refine ⟨iMem_lt_one_of_hi hm hok.1.2, ?_, ?_⟩
  · have hr : IMem (iRat 24 10000) ((24 : ℝ) / 10000) := by simpa using iMem_rat 24 (q := 10000) (by omega)
    exact iMem_le_of_hi_le_lo hr hm hok.1.1.2
  · have hmul := iMem_mulI (iMem_mul hm (iMem_add (iMem_mulI hiv 3) (iMem_mulI hlg21 2))) 30
    have hle := iMem_le_one_of_hi hmul hok.2
    push_cast at hle
    have : R.m * (3 / Real.log 2 + 2 * (Real.log 21 / Real.log 2)) * 30 ≤ 1 := by
      convert hle using 1; ring
    linarith

def mkCorner (ln2 iv lgB : I) (Ab : BaseData) : J × J × J × J × J × Bool :=
  let s := simpleV0 ln2 iv lgB Ab jZero jVar
  let dzB := jMulI s.2.2.1 4
  let p16 := Ab.2.1; let p16_2 := iSq p16; let p16_3 := iMul p16_2 p16
  let psiB := jAdd s.2.2.2.2.1 (jMulK s.2.1 (iMul Ab.2.2.2.1 (iAdd (iAdd iOne p16) p16_2)))
  let markB := jMulK s.2.1 p16_3
  let shiftB : J := (iZero, markB.2.1, markB.2.2)
  (s.1, markB, shiftB, psiB, dzB, s.2.2.2.2.2)

def baseRun : I → I → Nat → I → I → I × I × Bool
  | _, _, 0, m, fr => (m, fr, true)
  | ln2, iv, k + 1, m, fr =>
    let r := baseStep ln2 iv m fr
    let n := baseRun ln2 iv k r.2.1 r.2.2.1
    (n.1, n.2.1, r.2.2.2 && n.2.2)

def checkEnv (env : Env) : Bool :=
  let ln2 := lnUnit 2 1 34 1
  if decide (0 < ln2.1) then
    let iv := iInv ln2
    let lgB := logAtI ln2 B_INT 34 1
    let r16 := baseRun ln2 iv 16 iZero iZero
    let s16 := baseStep ln2 iv r16.1 r16.2.1
    let s17 := baseStep ln2 iv s16.2.1 s16.2.2.1
    let m18 := s17.2.1
    let ct18 := mkCtbl ln2 iv m18
    let anc17 := mkAnchor ln2 iv s17.1.1 34 1
    let anc18 := mkAnchor ln2 iv m18 34 1
    let cg := mkCorner ln2 iv lgB.1 s16.1
    let env' : Env := (ln2, iv, lgB.1, s16.1, s17.1, m18, ct18.1, anc17.1, anc18.1,
      cg.1, cg.2.1, cg.2.2.1, cg.2.2.2.1, cg.2.2.2.2.1)
    lgB.2 && r16.2.2 && s16.2.2.2 && s17.2.2.2 && ct18.2 && anc17.2 && anc18.2 && cg.2.2.2.2.2 &&
      checkBaseEq4 ln2 iv s16.1.1 && checkBaseEq4 ln2 iv s17.1.1 && beqEnv env' env
  else false

def armExtStep (ln2 iv lgB : I) (Fb : BaseData) (u mark psi du : J) (y : Option State) :
    J × J × J × J × Bool :=
  let yu := match y with | some st => st.1 | none => jZero
  let s := simpleV0 ln2 iv lgB Fb u yu
  let psi1 := jAdd s.2.2.2.2.1 (jMul s.2.1 psi)
  let mark1 := jMul s.2.1 mark
  let du1 := jMul s.2.1 du
  match y with
  | none => (s.1, mark1, psi1, du1, s.2.2.2.2.2)
  | some st =>
    let t4 := jMulI s.2.2.1 4
    (s.1, mark1, jAdd psi1 (jMul t4 st.2.2), jAdd du1 (jMulK t4 st.2.1), s.2.2.2.2.2)

def armStep (env : Env) (x : J) (e0 e1 e2 : Option State) : J × J × J × J × Bool :=
  let ln2 := env.1; let iv := env.2.1; let lgB := env.2.2.1
  let Fb := env.2.2.2.2.1; let anc17 := env.2.2.2.2.2.2.2.1
  let zB := env.2.2.2.2.2.2.2.2.2.1; let markB := env.2.2.2.2.2.2.2.2.2.2.1
  let shiftB := env.2.2.2.2.2.2.2.2.2.2.2.1; let psiB := env.2.2.2.2.2.2.2.2.2.2.2.2.1
  let dzB := env.2.2.2.2.2.2.2.2.2.2.2.2.2
  let c := coreD4Arm ln2 iv lgB Fb.1 zB shiftB x jVar Fb.2.2.2.2.2
  let ed0 := edge0 iv jVar jZero; let ed1 := edge1 iv x jVar jZero; let ed4 := edge4 iv x jVar jZero
  let pl0 := plainStep Fb x ed0.2.1
  let pl1 := plainStep Fb jVar ed1.2.1
  let pr4 := privStep iv zB markB anc17 psiB jZero ed4.2.1
  let psi := jAdd (jAdd (jAdd c.2.2.2.2.1 (jMul ed0.1 pl0.1)) (jMulI (jMul ed1.1 pl1.1) 4))
    (jMulI (jMul ed4.1 pr4.1) 4)
  let du := jAdd (jMulI c.2.2.1 4) (jMulI (jMul ed4.1 dzB) 4)
  let ok0 := c.2.2.2.2.2 && ed0.2.2 && ed1.2.2 && ed4.2.2 && pl0.2 && pl1.2 && pr4.2
  let a1 := armExtStep ln2 iv lgB Fb c.1 c.2.1 psi du e0
  let a2 := armExtStep ln2 iv lgB Fb a1.1 a1.2.1 a1.2.2.1 a1.2.2.2.1 e1
  let a3 := armExtStep ln2 iv lgB Fb a2.1 a2.2.1 a2.2.2.1 a2.2.2.2.1 e2
  (a3.1, a3.2.1, a3.2.2.1, a3.2.2.2.1, ok0 && a1.2.2.2.2 && a2.2.2.2.2 && a3.2.2.2.2)

def jointStep (env : Env) (prev : State) (e0 e1 e2 : Option State) : State × Bool :=
  let ln2 := env.1; let iv := env.2.1; let lgB := env.2.2.1
  let ct18 := env.2.2.2.2.2.2.1; let anc18 := env.2.2.2.2.2.2.2.2.1
  let x := prev.1
  let arm := armStep env x e0 e1 e2
  let z := arm.1; let a := arm.2.1; let h0 := arm.2.2.1; let dz := arm.2.2.2.1
  let t := jSub' z (jMul x a)
  let c := coreG72LED ln2 iv lgB t a x ct18
  let tot := jMulI c.2.1 9
  let ed0 := edge0 iv x x
  let pr := privStep iv z a anc18 h0 x ed0.2.1
  let psi := jAdd c.2.2.1 (jAdd (jMulI (jMul ed0.1 pr.1) 9) (jMul tot prev.2.2))
  let deriv := iAdd (iMul (jVal B_INT tot) prev.2.1) (iMulI (iMul (jVal B_INT ed0.1) (jVal B_INT dz)) 9)
  ((c.1, deriv, psi), arm.2.2.2.2 && c.2.2.2 && ed0.2.2 && pr.2)

def expand9Step (env : Env) (prev : State) : State × Bool :=
  let ln2 := env.1; let iv := env.2.1; let lgB := env.2.2.1; let Ab := env.2.2.2.1
  let c := coreG72LD ln2 iv lgB Ab.1 prev.1 Ab.2.2.2.2.2
  let tot := jMulI c.2.1 9
  let ed0 := edge0 iv prev.1 prev.1
  let pl := plainStep Ab prev.1 ed0.2.1
  let psi := jAdd c.2.2.1 (jAdd (jMulI (jMul ed0.1 pl.1) 9) (jMul tot prev.2.2))
  ((c.1, iMul (jVal B_INT tot) prev.2.1, psi), c.2.2.2 && ed0.2.2 && pl.2)

def closingZStep (env : Env) : J × J × J × Bool :=
  let ln2 := env.1; let iv := env.2.1; let lgB := env.2.2.1; let Ab := env.2.2.2.1
  let nv := jNeg jVar
  let c := coreZLD ln2 iv lgB Ab.1 jVar Ab.2.2.2.2.2
  let e0 := edge0 iv jVar nv; let e1 := edge1 iv jZero jVar nv; let e4 := edge4 iv jZero jVar nv
  let pl0 := plainStep Ab jZero e0.2.1
  let pl1 := plainStep Ab jVar e1.2.1
  let pl4 := plainStep Ab nv e4.2.1
  let psi := jAdd (jAdd (jAdd c.2.2.2.2.1 (jMul e0.1 pl0.1)) (jMulI (jMul e1.1 pl1.1) 4))
    (jMulI (jMul e4.1 pl4.1) 4)
  (c.2.2.1, c.2.2.2.1, psi, c.2.2.2.2.2 && e0.2.2 && e1.2.2 && e4.2.2 && pl0.2 && pl1.2 && pl4.2)

def checkJoint (env : Env) (prev : State) (e0 e1 e2 : Option State) (out : State) : Bool :=
  let r := jointStep env prev e0 e1 e2
  r.2 && stateSub r.1 out

def checkExpand9 (env : Env) (prev out : State) : Bool :=
  let r := expand9Step env prev
  r.2 && stateSub r.1 out

lemma coreD4LD_p0_0var_memC {mI : I} {mr : ℝ} (hm : IMem mI mr) :
    JMemC ((57 + mr) / 256) (evalLD D4_P0_LD (mkPow10V0 jZero jVar) mI)
      (fun b => coreFhat 0 mr 0 0 0 b 0 {0}) := by
  have hc := allRows_parts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlt : ∀ e ∈ D4_P0_LD, e.1 < 10 := by
    have h := hc; unfold checkRowLDV0 at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h; exact h.1
  have hmc := evalLD_memC hlt mkPow10V0_memC_0var hm
  have hc0 : ((D4_P0_LD.map fun e => (e.2.1 : ℝ) * mon10 0 0 e.1).sum +
      mr * (D4_P0_LD.map fun e => (e.2.2 : ℝ) * mon10 0 0 e.1).sum) / 256 = (57 + mr) / 256 := by
    rw [← rowLDV0_sound (by omega) hc mr 0 0, maskToFinset_1]
    unfold coreFhat
    have hs : Finset.univ.filter (fun T : Finset (Fin 9) => ({0} : Finset (Fin 9)) ⊆ T) =
        insert {0} ((Finset.univ.filter (fun T : Finset (Fin 9) => ({0} : Finset (Fin 9)) ⊆ T)).erase {0}) :=
      (Finset.insert_erase (by simp)).symm
    rw [hs, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hrest : ∑ T ∈ (Finset.univ.filter (fun T : Finset (Fin 9) => ({0} : Finset (Fin 9)) ⊆ T)).erase {0},
        fourierCoeffReal (coreCond (fun i => (0 : ℝ) + if isV i then 0 else 0)
          (fun i => mr + if isV i then 0 else 0)) T * ∏ j ∈ T \ {0}, bias3 0 0 0 j = 0 := by
      apply Finset.sum_eq_zero; intro T hT
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      have hne : (T \ {0}).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub
        exact hT.1 (Finset.Subset.antisymm hsub hT.2)
      obtain ⟨j, hj⟩ := hne
      rw [Finset.prod_eq_zero hj (by simp [bias3]), mul_zero]
    rw [hrest, add_zero, Finset.sdiff_self, Finset.prod_empty, mul_one, coreCond_fourier]
    have h1 : finsetToMask {0} = 1 := by rw [← maskToFinset_1, finsetToMask_maskToFinset (by omega)]
    rw [h1]
    have hck : L_LIST.getD 1 0 = 57 ∧ dInt 1 = 1 := by decide +kernel
    rw [hck.1, hck.2]; push_cast; ring
  rw [hc0] at hmc
  exact jMemC_congr hmc (fun b _ => by rw [← maskToFinset_1]; exact (rowLDV0_sound (by omega) hc mr 0 b).symm)

def DRIFT_I : I := iRat 1 1000000000000
noncomputable def DRIFT_R : ℝ := (1 : ℝ) / (1000000000000 : ℝ)

lemma iMem_DRIFT : IMem DRIFT_I DRIFT_R := by
  simpa [DRIFT_I, DRIFT_R] using iMem_rat 1 (q := 1000000000000) (by omega)

def checkClosingZ (env : Env) : Bool :=
  let r := closingZStep env
  r.2.2.2 && decide (0 < (jVal B_INT r.1).1) && decide (0 < (jVal B_INT r.2.1).1) &&
    decide (0 < (jVal B_INT r.2.2.1).1)

def checkBranch (st : State) (loI hiI : I) : Bool :=
  let u := st.1; let w := st.2.1; let g := st.2.2
  let a := iAdd u.2.1 (iMul B_INT u.2.2)
  let k := iAdd g.2.2 (iMul A_LYAP_I (iMul a (iSub' a iOne)))
  let e1 := iAdd g.1 (iMul loI (iAdd g.2.1 (iMul loI k)))
  let e2 := iAdd g.1 (iMul hiI (iAdd g.2.1 (iMul hiI k)))
  u.1 == iZero && decide (B_LO_I.2 ≤ (iMul loI a).1) && decide ((iMul hiI a).2 ≤ B_HI_I.1) &&
    decide (0 < a.1) && decide (a.2 < SCALE + SCALE) && decide (w.2 ≤ a.1) &&
    decide (k.2 < 0) && decide (DRIFT_I.2 ≤ e1.1) && decide (DRIFT_I.2 ≤ e2.1) &&
    decide ((iAbs (jVal B_INT u)).2 < SCALE)

end C71a

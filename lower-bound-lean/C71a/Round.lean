module

public import C71a.CoreD4

@[expose] public section

namespace C71a


def seedBit : MonGate where
  α := Unit; fn := idGate; hmono := (idGate_spec 0 0 (by norm_num)).1

def or2 (z : Bool → Bool) : Bool := z false || z true
def and2 (z : Bool → Bool) : Bool := z false && z true

def pairGate (A B : MonGate) : Bool → SigGate
  | false => { α := A.α, sig := ∅, fn := A.fn, hmono := A.hmono }
  | true => { α := B.α, sig := ∅, fn := B.fn, hmono := B.hmono }

def seedOr (A B : MonGate) : MonGate where
  α := (c : Bool) × (pairGate A B c).α
  fn := sigmaCompose or2 (fun c => (pairGate A B c).fn)
  hmono := sigmaCompose_mono
    (fun x y h => by
      have hf := h false; have ht := h true
      cases h1 : x false <;> cases h2 : x true <;> cases h3 : y false <;> cases h4 : y true <;>
        simp_all [or2])
    (fun | false => A.hmono | true => B.hmono)

def seedAnd (A B : MonGate) : MonGate where
  α := (c : Bool) × (pairGate A B c).α
  fn := sigmaCompose and2 (fun c => (pairGate A B c).fn)
  hmono := sigmaCompose_mono
    (fun x y h => by
      have hf := h false; have ht := h true
      cases h1 : x false <;> cases h2 : x true <;> cases h3 : y false <;> cases h4 : y true <;>
        simp_all [and2])
    (fun | false => A.hmono | true => B.hmono)

private lemma seedBit_mean : seedBit.mean0 = 0 :=
  (idGate_spec C_REAL 0 (by norm_num)).2.1

private lemma expBoolB_bin2 (op : (Bool → Bool) → Bool) (x : Bool → ℝ) :
    expBoolB x op =
      bitWt (x false) false * bitWt (x true) false * boolSign (op fun _ => false) +
      bitWt (x false) false * bitWt (x true) true * boolSign (op fun b => b) +
      bitWt (x false) true * bitWt (x true) false * boolSign (op fun b => !b) +
      bitWt (x false) true * bitWt (x true) true * boolSign (op fun _ => true) := by
  unfold expBoolB expB muB
  have hu : (Finset.univ : Finset (Bool → Bool)) =
      {fun _ => false, fun b => b, fun b => !b, fun _ => true} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f false <;> cases ht : f true
    · left; funext b; cases b <;> assumption
    · right; left; funext b; cases b <;> assumption
    · right; right; left; funext b; cases b <;> assumption
    · right; right; right; funext b; cases b <;> assumption
  have h1 : (fun _ : Bool => false) ∉ ({fun b => b, fun b => !b, fun _ => true} : Finset (Bool → Bool)) := by
    simp [funext_iff]
  have h2 : (fun b : Bool => b) ∉ ({fun b => !b, fun _ => true} : Finset (Bool → Bool)) := by
    simp [funext_iff]
  have h3 : (fun b : Bool => !b) ≠ (fun _ : Bool => true) := by simp [funext_iff]
  rw [hu, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
  simp only [Fintype.prod_bool, Bool.not_true, Bool.not_false]; ring

private lemma seedOr_mean (A B : MonGate) (hA : |A.mean0| < 1) (hB : |B.mean0| < 1) :
    (seedOr A B).mean0 = (1 + A.mean0 + B.mean0 - A.mean0 * B.mean0) / 2 := by
  have hx : ValidBias (fun c : Bool => expBoolB (fun _ => 0) (pairGate A B c).fn) := by
    intro c; cases c <;> assumption
  have hsp := sigmaCompose_spec C_REAL (f := or2) (y := fun _ : (c : Bool) × (pairGate A B c).α => (0 : ℝ))
    vb0 (fun x y h => by
      have hf := h false; have ht := h true
      cases h1 : x false <;> cases h2 : x true <;> cases h3 : y false <;> cases h4 : y true <;>
        simp_all [or2])
    (fun | false => A.hmono | true => B.hmono) hx
  change expBoolB (fun _ => 0) (sigmaCompose or2 fun i => (pairGate A B i).fn) = _; rw [hsp.2.1, expBoolB_bin2]
  change bitWt A.mean0 false * bitWt B.mean0 false * boolSign (or2 fun _ => false) +
    bitWt A.mean0 false * bitWt B.mean0 true * boolSign (or2 fun b => b) +
    bitWt A.mean0 true * bitWt B.mean0 false * boolSign (or2 fun b => !b) +
    bitWt A.mean0 true * bitWt B.mean0 true * boolSign (or2 fun _ => true) = _
  simp only [bitWt, boolSign, or2, Bool.false_or, Bool.true_or, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true]
  ring

private lemma seedAnd_mean (A B : MonGate) (hA : |A.mean0| < 1) (hB : |B.mean0| < 1) :
    (seedAnd A B).mean0 = (-1 + A.mean0 + B.mean0 + A.mean0 * B.mean0) / 2 := by
  have hx : ValidBias (fun c : Bool => expBoolB (fun _ => 0) (pairGate A B c).fn) := by
    intro c; cases c <;> assumption
  have hsp := sigmaCompose_spec C_REAL (f := and2) (y := fun _ : (c : Bool) × (pairGate A B c).α => (0 : ℝ))
    vb0 (fun x y h => by
      have hf := h false; have ht := h true
      cases h1 : x false <;> cases h2 : x true <;> cases h3 : y false <;> cases h4 : y true <;>
        simp_all [and2])
    (fun | false => A.hmono | true => B.hmono) hx
  change expBoolB (fun _ => 0) (sigmaCompose and2 fun i => (pairGate A B i).fn) = _; rw [hsp.2.1, expBoolB_bin2]
  change bitWt A.mean0 false * bitWt B.mean0 false * boolSign (and2 fun _ => false) +
    bitWt A.mean0 false * bitWt B.mean0 true * boolSign (and2 fun b => b) +
    bitWt A.mean0 true * bitWt B.mean0 false * boolSign (and2 fun b => !b) +
    bitWt A.mean0 true * bitWt B.mean0 true * boolSign (and2 fun _ => true) = _
  simp only [bitWt, boolSign, and2, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
    ↓reduceIte, Bool.false_eq_true]
  ring

def seedAndBits : Nat → MonGate → MonGate
  | 0, G => G
  | k + 1, G => seedAnd seedBit (seedAndBits k G)

private lemma seedAndBits_mean : ∀ (k : Nat) (G : MonGate), |G.mean0| < 1 →
    (seedAndBits k G).mean0 = (G.mean0 + 1) / (2 : ℝ) ^ k - 1
  | 0, G, _ => by simp [seedAndBits]
  | k + 1, G, hG => by
    have ih := seedAndBits_mean k G hG
    have hlt : |(seedAndBits k G).mean0| < 1 := by
      rw [ih, abs_lt]; have := abs_lt.mp hG
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      constructor
      · have : 0 < (G.mean0 + 1) / (2 : ℝ) ^ k := div_pos (by linarith) (by linarith)
        linarith
      · have : (G.mean0 + 1) / (2 : ℝ) ^ k < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
    simp only [seedAndBits]
    rw [seedAnd_mean seedBit _ (by rw [seedBit_mean]; norm_num) hlt, seedBit_mean, ih, pow_succ]
    ring

def seedG0 : MonGate :=
  let g0 := seedOr seedBit seedBit
  let g1 := seedAnd seedBit g0
  let g2 := seedOr seedBit (seedOr seedBit (seedOr seedBit g1))
  seedOr seedBit (seedAndBits 11 g2)

lemma seedG0_mean : seedG0.mean0 = (59 : ℝ) / 131072 := by
  have hb : |seedBit.mean0| < 1 := by rw [seedBit_mean]; norm_num
  have h0 : (seedOr seedBit seedBit).mean0 = 1 / 2 := by rw [seedOr_mean _ _ hb hb, seedBit_mean]; norm_num
  have h1 : (seedAnd seedBit (seedOr seedBit seedBit)).mean0 = -1 / 4 := by
    rw [seedAnd_mean _ _ hb (by rw [h0]; norm_num), seedBit_mean, h0]; norm_num
  have h2a : (seedOr seedBit (seedAnd seedBit (seedOr seedBit seedBit))).mean0 = 3 / 8 := by
    rw [seedOr_mean _ _ hb (by rw [h1]; norm_num), seedBit_mean, h1]; norm_num
  have h2b : (seedOr seedBit (seedOr seedBit (seedAnd seedBit (seedOr seedBit seedBit)))).mean0 = 11 / 16 := by
    rw [seedOr_mean _ _ hb (by rw [h2a]; norm_num), seedBit_mean, h2a]; norm_num
  have h2 : (seedOr seedBit (seedOr seedBit (seedOr seedBit (seedAnd seedBit (seedOr seedBit seedBit))))).mean0 = 27 / 32 := by
    rw [seedOr_mean _ _ hb (by rw [h2b]; norm_num), seedBit_mean, h2b]; norm_num
  have h3 := seedAndBits_mean 11 _ (by rw [h2]; norm_num)
  rw [h2] at h3
  unfold seedG0; dsimp only
  rw [seedOr_mean _ _ hb (by rw [h3]; norm_num), seedBit_mean, h3]; norm_num


lemma exists_pos_psi_in_B {stL stH : State}
    (hL : ValidState stL) (hH : ValidState stH)
    (hcL : checkBranch stL B_LO_I B_MID_I = true)
    (hcH : checkBranch stH B_MID_I B_HI_I = true) :
    ∃ G : MonGate, IMem B_INT G.mean0 ∧ 0 < G.psi0 := by
  have stepL := checkBranch_sound hL iMem_B_LO iMem_B_MID le_rfl
    (by unfold B_MID_R B_HI_R; norm_num) hcL
  have stepH := checkBranch_sound hH iMem_B_MID iMem_B_HI
    (by unfold B_LO_R B_MID_R; norm_num) le_rfl hcH
  by_contra hnone
  push Not at hnone
  have hstep : ∀ G : MonGate, B_LO_R ≤ G.mean0 → G.mean0 ≤ B_HI_R →
      ∃ G' : MonGate, B_LO_R ≤ G'.mean0 ∧ G'.mean0 ≤ B_HI_R ∧ G.lyap + DRIFT_R / 2 ≤ G'.lyap := by
    intro G h1 h2
    have hp := hnone G (iMem_B_of_Icc h1 h2)
    rcases le_or_gt G.mean0 B_MID_R with hm | hm
    · exact stepL G h1 hm hp
    · exact stepH G hm.le h2 hp
  have hiter : ∀ n : ℕ, ∃ G : MonGate, B_LO_R ≤ G.mean0 ∧ G.mean0 ≤ B_HI_R ∧
      seedG0.lyap + (n : ℝ) * (DRIFT_R / 2) ≤ G.lyap := by
    intro n; induction n with
    | zero =>
      refine ⟨seedG0, ?_, ?_, by simp⟩
      · rw [seedG0_mean]; unfold B_LO_R; norm_num
      · rw [seedG0_mean]; unfold B_HI_R; norm_num
    | succ n ih =>
      obtain ⟨G, h1, h2, hly⟩ := ih
      obtain ⟨G', h1', h2', hly'⟩ := hstep G h1 h2
      exact ⟨G', h1', h2', by push_cast; linarith⟩
  have hd_pos : 0 < DRIFT_R / 2 := by unfold DRIFT_R; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt ((A_LYAP_R * B_HI_R - seedG0.lyap) / (DRIFT_R / 2))
  obtain ⟨G, h1, h2, hly⟩ := hiter N
  have hp := hnone G (iMem_B_of_Icc h1 h2)
  have hm_pos : 0 < G.mean0 := lt_of_lt_of_le (by unfold B_LO_R; norm_num) h1
  have hdiv_le : G.psi0 / G.mean0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp hm_pos.le
  have hly_le : G.lyap ≤ A_LYAP_R * B_HI_R := by
    unfold MonGate.lyap
    have hA : 0 ≤ A_LYAP_R := by unfold A_LYAP_R; norm_num
    nlinarith
  have hN' : A_LYAP_R * B_HI_R - seedG0.lyap < (N : ℝ) * (DRIFT_R / 2) := (div_lt_iff₀ hd_pos).mp hN
  linarith

lemma inf_gt_one_of_balanced_pos_psi {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hm : IsMonotone f) (hbal : fourierCoeff f ∅ = 0)
    (hpsi : 0 < specEntropy f - C_REAL * (totalInfluence f - 1)) :
    1 < totalInfluence f := by
  by_contra hle; push Not at hle
  have hp := parseval_bool_on f
  have hge_zero : ∀ S : Finset (Fin n), 0 ≤ ((S.card : ℝ) - 1) * (fourierCoeffOn f S) ^ 2 ∨ S = ∅ := by
    intro S; by_cases hS : S = ∅
    · exact Or.inr hS
    · left; have hc : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hc)) (sq_nonneg _)
  have hfc_eq : ∀ S, fourierCoeffOn f S = fourierCoeff f S := fun S => by
    unfold fourierCoeffOn fourierCoeffReal fourierCoeff walshCharOn walshChar; rw [Fintype.card_fin]
  have hI_eq : totalInfluenceOn f = totalInfluence f := by
    unfold totalInfluenceOn totalInfluence; simp_rw [hfc_eq]
  have hH_eq : specEntropyOn f = specEntropy f := by
    unfold specEntropyOn specEntropyReal specEntropy
    exact Finset.sum_congr rfl fun S _ => congrArg entTerm (hfc_eq S)
  have hsum_le : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      ((S.card : ℝ) - 1) * (fourierCoeffOn f S) ^ 2 ≤ 0 := by
    have h1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        ((S.card : ℝ) - 1) * (fourierCoeffOn f S) ^ 2 =
        totalInfluenceOn f - ∑ S : Finset (Fin n), (fourierCoeffOn f S) ^ 2 := by
      have hs := Finset.sum_erase_add Finset.univ (fun S : Finset (Fin n) =>
        ((S.card : ℝ) - 1) * (fourierCoeffOn f S) ^ 2) (Finset.mem_univ ∅)
      have h0 : (((∅ : Finset (Fin n)).card : ℝ) - 1) * (fourierCoeffOn f ∅) ^ 2 = 0 := by
        rw [hfc_eq, hbal]; ring
      rw [h0, add_zero] at hs; rw [hs]
      unfold totalInfluenceOn; rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro S _; ring
    rw [h1, hp, hI_eq]; linarith
  have hzero_ge2 : ∀ S : Finset (Fin n), 2 ≤ S.card → fourierCoeffOn f S = 0 := by
    intro S hS2
    have hne : S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
      exact Finset.mem_erase.mpr ⟨(Finset.card_pos.mp (by omega : 0 < S.card)).ne_empty, Finset.mem_univ S⟩
    have hterm : ((S.card : ℝ) - 1) * (fourierCoeffOn f S) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun T hT => (hge_zero T).resolve_right (Finset.mem_erase.mp hT).1)).mp
        (le_antisymm hsum_le (Finset.sum_nonneg (fun T hT => (hge_zero T).resolve_right (Finset.mem_erase.mp hT).1))) S hne
    have hc : (S.card : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
      linarith only [h2]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hc)
  have honly1 : ∀ (g : Finset (Fin n) → ℝ), (∀ S, S.card ≠ 1 → g S = 0) →
      ∑ S : Finset (Fin n), g S = ∑ i : Fin n, g {i} := fun g hg => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n))))
      (fun S _ hS => hg S fun h1 => by
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact hS (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
  have hnot1 : ∀ S : Finset (Fin n), S.card ≠ 1 → fourierCoeffOn f S = 0 := fun S h1 => by
    by_cases h0 : S.card = 0
    · rw [Finset.card_eq_zero.mp h0, hfc_eq, hbal]
    · exact hzero_ge2 S (by omega)
  have hsq1 : ∑ i : Fin n, (fourierCoeffOn f {i}) ^ 2 = 1 := by
    rw [← hp, honly1 _ (fun S h => by rw [hnot1 S h]; ring)]
  have hinv := fourier_inversion (fun x => boolSign (f x)) (fun _ => true)
  have hsum_eq : ∑ i : Fin n, fourierCoeffOn f {i} = boolSign (f fun _ => true) := by
    rw [← hinv, honly1 (fun S => fourierCoeffReal (fun x => boolSign (f x)) S * walshCharOn S (fun _ => true))
      (fun S h => by change fourierCoeffOn f S * _ = 0; rw [hnot1 S h, zero_mul])]
    apply Finset.sum_congr rfl; intro i _; simp [walshCharOn, boolSign, fourierCoeffOn]
  have hnn : ∀ i : Fin n, 0 ≤ fourierCoeffOn f {i} := fun i => by
    rw [← coordInfluenceOn_eq_fourierCoeffOn_singleton hm i]
    unfold coordInfluenceOn; apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro x _; split_ifs <;> norm_num
  have hsq_sum : (∑ i : Fin n, fourierCoeffOn f {i}) ^ 2 = 1 := by rw [hsum_eq, boolSign_sq]
  have hne_all : ∃ i0 : Fin n, fourierCoeffOn f {i0} ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hsq1
  obtain ⟨i0, hi0⟩ := hne_all
  have hother : ∀ j : Fin n, j ≠ i0 → fourierCoeffOn f {j} = 0 := fun j hj => by
    have hdiff : ∑ a : Fin n, ∑ b : Fin n, fourierCoeffOn f {a} * fourierCoeffOn f {b} =
        ∑ a : Fin n, (fourierCoeffOn f {a}) ^ 2 := by
      rw [← Finset.sum_mul_sum, ← sq, hsq_sum, hsq1]
    have hcross : ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a,
        fourierCoeffOn f {a} * fourierCoeffOn f {b} = 0 := by
      have hs : ∑ a : Fin n, ∑ b : Fin n, fourierCoeffOn f {a} * fourierCoeffOn f {b} =
          (∑ a : Fin n, (fourierCoeffOn f {a}) ^ 2) +
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, fourierCoeffOn f {a} * fourierCoeffOn f {b} := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), sq]
      linarith
    have ha0 : ∑ b ∈ Finset.univ.erase i0, fourierCoeffOn f {i0} * fourierCoeffOn f {b} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hnn a) (hnn b))).mp
        hcross i0 (Finset.mem_univ i0)
    have hmul0 : fourierCoeffOn f {i0} * fourierCoeffOn f {j} = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hnn i0) (hnn b))).mp
        ha0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact (mul_eq_zero.mp hmul0).resolve_left hi0
  have hi0_sq : (fourierCoeffOn f {i0}) ^ 2 = 1 := by
    rw [← hsq1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have : ∑ j ∈ Finset.univ.erase i0, (fourierCoeffOn f {j}) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hother j (Finset.mem_erase.mp hj).1]; ring
    linarith
  have hI1 : totalInfluence f = 1 := by
    rw [← hI_eq]; unfold totalInfluenceOn
    rw [honly1 _ (fun S h => by rw [hnot1 S h]; ring)]; simp [hsq1]
  have hH0 : specEntropy f = 0 := by
    rw [← hH_eq]; unfold specEntropyOn specEntropyReal
    apply Finset.sum_eq_zero; intro S _
    by_cases h1 : S.card = 1
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      by_cases hj : j = i0
      · rw [hj]; change entTerm (fourierCoeffOn f {i0}) = 0
        rw [entTerm_eq_entH, hi0_sq, entH_one]
      · change entTerm (fourierCoeffOn f {j}) = 0; rw [hother j hj, entTerm_zero']
    · change entTerm (fourierCoeffOn f S) = 0; rw [hnot1 S h1, entTerm_zero']
  rw [hH0, hI1] at hpsi; linarith

theorem exists_witness_of_cert {env : Env} {stL stH : State}
    (henv : ValidEnv env) (hZ : checkClosingZ env = true)
    (hL : ValidState stL) (hH : ValidState stH)
    (hcL : checkBranch stL B_LO_I B_MID_I = true)
    (hcH : checkBranch stH B_MID_I B_HI_I = true) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      IsMonotone f ∧ fourierCoeff f ∅ = 0 ∧ 1 < totalInfluence f ∧
      specEntropy f / (totalInfluence f - 1) > C_REAL := by
  obtain ⟨G, hGb, hGp⟩ := exists_pos_psi_in_B hL hH hcL hcH
  obtain ⟨F, hFm, hFp⟩ := checkClosingZ_sound henv hZ G hGb hGp
  let n := Fintype.card F.α
  let e : F.α ≃ Fin n := Fintype.equivFin F.α
  let f : (Fin n → Bool) → Bool := transportBool e F.fn
  have hfm : IsMonotone f := (isMonotoneOn_transportBool e F.fn).mpr F.hmono
  have hbalF : fourierCoeffOn F.fn ∅ = 0 := by
    have : expBoolB (fun _ : F.α => (0 : ℝ)) F.fn = fourierCoeffOn F.fn ∅ := by
      unfold expBoolB fourierCoeffOn; rw [← fhatB_empty, fhatB_zero]
    exact this.symm.trans hFm
  have hfc_f : ∀ S, fourierCoeffOn f S = fourierCoeff f S := fun S => by
    unfold fourierCoeffOn fourierCoeffReal fourierCoeff walshCharOn walshChar; rw [Fintype.card_fin]
  have hbal : fourierCoeff f ∅ = 0 := by rw [← hfc_f, fourierCoeffOn_transportBool_empty, hbalF]
  have hHF : specEntropy f = specEntropyOn F.fn := by
    have heq : specEntropy f = specEntropyOn f := by
      unfold specEntropy specEntropyOn specEntropyReal
      exact Finset.sum_congr rfl fun S _ => congrArg entTerm (hfc_f S).symm
    exact heq.trans (specEntropyOn_transportBool e F.fn)
  have hIF : totalInfluence f = totalInfluenceOn F.fn := by
    have heq : totalInfluence f = totalInfluenceOn f := by
      unfold totalInfluence totalInfluenceOn; simp_rw [← hfc_f]
    exact heq.trans (totalInfluenceOn_transportBool e F.fn)
  have hpsi : 0 < specEntropy f - C_REAL * (totalInfluence f - 1) := by
    rw [hHF, hIF]
    have h0 : F.psi0 = specEntropyOn F.fn - C_REAL * (totalInfluenceOn F.fn - 1) := by
      unfold MonGate.psi0 psiB
      rw [entB_zero, infB_zero]
      change specEntropyOn F.fn - etaB F.mean0 - C_REAL * (totalInfluenceOn F.fn - 1 + F.mean0 ^ 2) = _
      rw [hFm, etaB_zero]; ring
    linarith
  have hI1 := inf_gt_one_of_balanced_pos_psi hfm hbal hpsi
  refine ⟨n, f, hfm, hbal, hI1, ?_⟩
  rw [gt_iff_lt, lt_div_iff₀ (by linarith : 0 < totalInfluence f - 1)]; linarith

end C71a

module

public import C71a.CertStates

@[expose] public section

namespace C71a

lemma ck_T1_1 : checkJoint ENV S_ZERO (some T0_8) none (some T0_3) T1_1 = true := by decide +kernel
lemma ck_T1_2 : checkJoint ENV T1_1 (some T0_8) none (some T0_3) T1_2 = true := by decide +kernel

end C71a

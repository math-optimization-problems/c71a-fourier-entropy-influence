module

public import C71a.CertStates
public import C71a.Cert_06

@[expose] public section

namespace C71a

lemma ck_T2_7 : checkJoint ENV T2_6 (some T1_8) none (some T1_4) T2_7 = true := by decide +kernel
lemma ck_T3_1 : checkJoint ENV S_ZERO (some T2_7) (some T2_4) (some T2_3) T3_1 = true := by decide +kernel

end C71a

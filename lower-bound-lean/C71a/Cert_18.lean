module

public import C71a.CertStates
public import C71a.Cert_13

@[expose] public section

namespace C71a

lemma ck_T4_7 : checkJoint ENV T4_6 (some T3_7) (some T3_4) (some T3_4) T4_7 = true := by decide +kernel
lemma ck_T5_1 : checkJoint ENV S_ZERO (some T4_7) (some T4_3) (some T4_3) T5_1 = true := by decide +kernel

end C71a

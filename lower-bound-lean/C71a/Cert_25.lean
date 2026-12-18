module

public import C71a.CertStates
public import C71a.Cert_20

@[expose] public section

namespace C71a

lemma ck_T6_7 : checkJoint ENV T6_6 (some T5_7) (some T5_3) (some T5_3) T6_7 = true := by decide +kernel
lemma ck_T7_1 : checkJoint ENV S_ZERO (some T6_7) (some T6_4) (some T6_4) T7_1 = true := by decide +kernel

end C71a

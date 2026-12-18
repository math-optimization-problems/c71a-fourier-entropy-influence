module

public import C71a.CertStates
public import C71a.Cert_17

@[expose] public section

namespace C71a

lemma ck_T6_1 : checkJoint ENV S_ZERO (some T5_7) (some T5_3) (some T5_3) T6_1 = true := by decide +kernel
lemma ck_T6_2 : checkJoint ENV T6_1 (some T5_7) (some T5_3) (some T5_3) T6_2 = true := by decide +kernel

end C71a

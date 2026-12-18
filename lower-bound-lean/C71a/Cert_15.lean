module

public import C71a.CertStates
public import C71a.Cert_10

@[expose] public section

namespace C71a

lemma ck_T4_1 : checkJoint ENV S_ZERO (some T3_7) (some T3_4) (some T3_4) T4_1 = true := by decide +kernel
lemma ck_T4_2 : checkJoint ENV T4_1 (some T3_7) (some T3_4) (some T3_4) T4_2 = true := by decide +kernel

end C71a

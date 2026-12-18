module

public import C71a.CertStates
public import C71a.Cert_12

@[expose] public section

namespace C71a

lemma ck_T4_5 : checkJoint ENV T4_4 (some T3_7) (some T3_4) (some T3_4) T4_5 = true := by decide +kernel
lemma ck_T4_6 : checkJoint ENV T4_5 (some T3_7) (some T3_4) (some T3_4) T4_6 = true := by decide +kernel

end C71a

module

public import C71a.CertStates
public import C71a.Cert_11

@[expose] public section

namespace C71a

lemma ck_T4_3 : checkJoint ENV T4_2 (some T3_7) (some T3_4) (some T3_4) T4_3 = true := by decide +kernel
lemma ck_T4_4 : checkJoint ENV T4_3 (some T3_7) (some T3_4) (some T3_4) T4_4 = true := by decide +kernel

end C71a

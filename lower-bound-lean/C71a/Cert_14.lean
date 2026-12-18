module

public import C71a.CertStates
public import C71a.Cert_09

@[expose] public section

namespace C71a

lemma ck_T3_6 : checkJoint ENV T3_5 (some T2_7) (some T2_4) (some T2_3) T3_6 = true := by decide +kernel
lemma ck_T3_7 : checkJoint ENV T3_6 (some T2_7) (some T2_4) (some T2_3) T3_7 = true := by decide +kernel

end C71a

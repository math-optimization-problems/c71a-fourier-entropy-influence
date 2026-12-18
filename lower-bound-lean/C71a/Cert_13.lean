module

public import C71a.CertStates
public import C71a.Cert_08

@[expose] public section

namespace C71a

lemma ck_T3_4 : checkJoint ENV T3_3 (some T2_7) (some T2_4) (some T2_3) T3_4 = true := by decide +kernel
lemma ck_T3_5 : checkJoint ENV T3_4 (some T2_7) (some T2_4) (some T2_3) T3_5 = true := by decide +kernel

end C71a

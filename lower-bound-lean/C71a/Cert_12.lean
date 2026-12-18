module

public import C71a.CertStates
public import C71a.Cert_07

@[expose] public section

namespace C71a

lemma ck_T3_2 : checkJoint ENV T3_1 (some T2_7) (some T2_4) (some T2_3) T3_2 = true := by decide +kernel
lemma ck_T3_3 : checkJoint ENV T3_2 (some T2_7) (some T2_4) (some T2_3) T3_3 = true := by decide +kernel

end C71a

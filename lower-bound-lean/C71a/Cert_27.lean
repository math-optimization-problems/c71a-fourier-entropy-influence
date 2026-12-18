module

public import C71a.CertStates
public import C71a.Cert_22

@[expose] public section

namespace C71a

lemma ck_T7_4 : checkJoint ENV T7_3 (some T6_7) (some T6_4) (some T6_4) T7_4 = true := by decide +kernel
lemma ck_T7_5 : checkJoint ENV T7_4 (some T6_7) (some T6_4) (some T6_4) T7_5 = true := by decide +kernel

end C71a

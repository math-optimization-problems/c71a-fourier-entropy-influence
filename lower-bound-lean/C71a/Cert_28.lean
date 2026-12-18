module

public import C71a.CertStates
public import C71a.Cert_23

@[expose] public section

namespace C71a

lemma ck_T7_6 : checkJoint ENV T7_5 (some T6_7) (some T6_4) (some T6_4) T7_6 = true := by decide +kernel
lemma ck_T7_7 : checkJoint ENV T7_6 (some T6_7) (some T6_4) (some T6_4) T7_7 = true := by decide +kernel

end C71a

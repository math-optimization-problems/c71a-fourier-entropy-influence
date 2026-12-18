module

public import C71a.CertStates
public import C71a.Cert_21

@[expose] public section

namespace C71a

lemma ck_T7_2 : checkJoint ENV T7_1 (some T6_7) (some T6_4) (some T6_4) T7_2 = true := by decide +kernel
lemma ck_T7_3 : checkJoint ENV T7_2 (some T6_7) (some T6_4) (some T6_4) T7_3 = true := by decide +kernel

end C71a

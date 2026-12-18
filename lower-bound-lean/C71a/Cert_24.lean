module

public import C71a.CertStates
public import C71a.Cert_19

@[expose] public section

namespace C71a

lemma ck_T6_5 : checkJoint ENV T6_4 (some T5_7) (some T5_3) (some T5_3) T6_5 = true := by decide +kernel
lemma ck_T6_6 : checkJoint ENV T6_5 (some T5_7) (some T5_3) (some T5_3) T6_6 = true := by decide +kernel

end C71a

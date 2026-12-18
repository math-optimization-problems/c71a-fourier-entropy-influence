module

public import C71a.CertStates
public import C71a.Cert_18

@[expose] public section

namespace C71a

lemma ck_T6_3 : checkJoint ENV T6_2 (some T5_7) (some T5_3) (some T5_3) T6_3 = true := by decide +kernel
lemma ck_T6_4 : checkJoint ENV T6_3 (some T5_7) (some T5_3) (some T5_3) T6_4 = true := by decide +kernel

end C71a

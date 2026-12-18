module

public import C71a.CertStates
public import C71a.Cert_15

@[expose] public section

namespace C71a

lemma ck_T5_4 : checkJoint ENV T5_3 (some T4_7) (some T4_3) (some T4_3) T5_4 = true := by decide +kernel
lemma ck_T5_5 : checkJoint ENV T5_4 (some T4_7) (some T4_3) (some T4_3) T5_5 = true := by decide +kernel

end C71a

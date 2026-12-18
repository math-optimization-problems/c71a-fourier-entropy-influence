module

public import C71a.CertStates
public import C71a.Cert_16

@[expose] public section

namespace C71a

lemma ck_T5_6 : checkJoint ENV T5_5 (some T4_7) (some T4_3) (some T4_3) T5_6 = true := by decide +kernel
lemma ck_T5_7 : checkJoint ENV T5_6 (some T4_7) (some T4_3) (some T4_3) T5_7 = true := by decide +kernel

end C71a

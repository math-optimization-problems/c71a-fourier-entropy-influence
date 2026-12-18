module

public import C71a.CertStates
public import C71a.Cert_14

@[expose] public section

namespace C71a

lemma ck_T5_2 : checkJoint ENV T5_1 (some T4_7) (some T4_3) (some T4_3) T5_2 = true := by decide +kernel
lemma ck_T5_3 : checkJoint ENV T5_2 (some T4_7) (some T4_3) (some T4_3) T5_3 = true := by decide +kernel

end C71a

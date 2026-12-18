module

public import C71a.CertStates
public import C71a.Cert_25

@[expose] public section

namespace C71a

lemma ck_T8_3 : checkJoint ENV T8_2 (some T7_7) none (some T7_4) T8_3 = true := by decide +kernel
lemma ck_T8_4 : checkJoint ENV T8_3 (some T7_7) none (some T7_4) T8_4 = true := by decide +kernel

end C71a

module

public import C71a.CertStates
public import C71a.Cert_27

@[expose] public section

namespace C71a

lemma ck_T8_7 : checkJoint ENV T8_6 (some T7_7) none (some T7_4) T8_7 = true := by decide +kernel
lemma ck_T8_8 : checkJoint ENV T8_7 (some T7_7) none (some T7_4) T8_8 = true := by decide +kernel

end C71a

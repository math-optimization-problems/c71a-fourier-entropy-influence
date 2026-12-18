module

public import C71a.CertStates
public import C71a.Cert_26

@[expose] public section

namespace C71a

lemma ck_T8_5 : checkJoint ENV T8_4 (some T7_7) none (some T7_4) T8_5 = true := by decide +kernel
lemma ck_T8_6 : checkJoint ENV T8_5 (some T7_7) none (some T7_4) T8_6 = true := by decide +kernel

end C71a

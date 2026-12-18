module

public import C71a.CertStates
public import C71a.Cert_24

@[expose] public section

namespace C71a

lemma ck_T8_1 : checkJoint ENV S_ZERO (some T7_7) none (some T7_4) T8_1 = true := by decide +kernel
lemma ck_T8_2 : checkJoint ENV T8_1 (some T7_7) none (some T7_4) T8_2 = true := by decide +kernel

end C71a

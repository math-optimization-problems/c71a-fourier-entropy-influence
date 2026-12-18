module

public import C71a.CertStates
public import C71a.Cert_02

@[expose] public section

namespace C71a

lemma ck_T1_7 : checkJoint ENV T1_6 (some T0_8) none (some T0_3) T1_7 = true := by decide +kernel
lemma ck_T1_8 : checkJoint ENV T1_7 (some T0_8) none (some T0_3) T1_8 = true := by decide +kernel

end C71a

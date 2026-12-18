module

public import C71a.CertStates
public import C71a.Cert_01

@[expose] public section

namespace C71a

lemma ck_T1_5 : checkJoint ENV T1_4 (some T0_8) none (some T0_3) T1_5 = true := by decide +kernel
lemma ck_T1_6 : checkJoint ENV T1_5 (some T0_8) none (some T0_3) T1_6 = true := by decide +kernel

end C71a

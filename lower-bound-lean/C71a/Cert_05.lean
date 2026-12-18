module

public import C71a.CertStates
public import C71a.Cert_00

@[expose] public section

namespace C71a

lemma ck_T1_3 : checkJoint ENV T1_2 (some T0_8) none (some T0_3) T1_3 = true := by decide +kernel
lemma ck_T1_4 : checkJoint ENV T1_3 (some T0_8) none (some T0_3) T1_4 = true := by decide +kernel

end C71a

module

public import C71a.CertStates
public import C71a.Cert_03

@[expose] public section

namespace C71a

lemma ck_T2_1 : checkJoint ENV S_ZERO (some T1_8) none (some T1_4) T2_1 = true := by decide +kernel
lemma ck_T2_2 : checkJoint ENV T2_1 (some T1_8) none (some T1_4) T2_2 = true := by decide +kernel

end C71a

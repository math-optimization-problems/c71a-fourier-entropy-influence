module

public import C71a.CertStates
public import C71a.Cert_04

@[expose] public section

namespace C71a

lemma ck_T2_3 : checkJoint ENV T2_2 (some T1_8) none (some T1_4) T2_3 = true := by decide +kernel
lemma ck_T2_4 : checkJoint ENV T2_3 (some T1_8) none (some T1_4) T2_4 = true := by decide +kernel

end C71a

module

public import C71a.CertStates
public import C71a.Cert_05

@[expose] public section

namespace C71a

lemma ck_T2_5 : checkJoint ENV T2_4 (some T1_8) none (some T1_4) T2_5 = true := by decide +kernel
lemma ck_T2_6 : checkJoint ENV T2_5 (some T1_8) none (some T1_4) T2_6 = true := by decide +kernel

end C71a

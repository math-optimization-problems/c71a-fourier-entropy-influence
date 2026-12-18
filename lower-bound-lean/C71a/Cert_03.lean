module

public import C71a.CertStates

@[expose] public section

namespace C71a

lemma ck_T0_7 : checkJoint ENV T0_6 none none none T0_7 = true := by decide +kernel
lemma ck_T0_8 : checkJoint ENV T0_7 none none none T0_8 = true := by decide +kernel

end C71a

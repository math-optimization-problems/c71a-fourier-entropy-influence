module

public import C71a.CertStates

@[expose] public section

namespace C71a

lemma ck_T0_5 : checkJoint ENV T0_4 none none none T0_5 = true := by decide +kernel
lemma ck_T0_6 : checkJoint ENV T0_5 none none none T0_6 = true := by decide +kernel

end C71a

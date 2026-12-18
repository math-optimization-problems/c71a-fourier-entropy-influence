module

public import C71a.CertStates

@[expose] public section

namespace C71a

lemma ck_T0_3 : checkJoint ENV T0_2 none none none T0_3 = true := by decide +kernel
lemma ck_T0_4 : checkJoint ENV T0_3 none none none T0_4 = true := by decide +kernel

end C71a

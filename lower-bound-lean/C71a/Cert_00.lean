module

public import C71a.CertStates

@[expose] public section

namespace C71a

lemma ck_T0_1 : checkJoint ENV S_ZERO none none none T0_1 = true := by decide +kernel
lemma ck_T0_2 : checkJoint ENV T0_1 none none none T0_2 = true := by decide +kernel

end C71a

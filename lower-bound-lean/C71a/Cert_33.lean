module

public import C71a.CertStates
public import C71a.Cert_28

@[expose] public section

namespace C71a

lemma ck_ST_L1 : checkExpand9 ENV T8_8 ST_L1 = true := by decide +kernel
lemma ck_ST_L : checkExpand9 ENV ST_L1 ST_L = true := by decide +kernel

end C71a

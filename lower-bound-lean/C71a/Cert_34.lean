module

public import C71a.CertStates
public import C71a.Cert_29

@[expose] public section

namespace C71a

lemma ck_ST_H1 : checkExpand9 ENV T8_7 ST_H1 = true := by decide +kernel
lemma ck_ST_H2 : checkExpand9 ENV ST_H1 ST_H2 = true := by decide +kernel

end C71a

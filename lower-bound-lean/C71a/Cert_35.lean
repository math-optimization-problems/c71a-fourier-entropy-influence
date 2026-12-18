module

public import C71a.CertStates
public import C71a.Cert_30

@[expose] public section

namespace C71a

lemma ck_ST_H : checkExpand9 ENV ST_H2 ST_H = true := by decide +kernel

end C71a

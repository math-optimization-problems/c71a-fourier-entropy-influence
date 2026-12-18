module

public import C71a.CertStates
public import C71a.Cert_00
public import C71a.Cert_01
public import C71a.Cert_02
public import C71a.Cert_03
public import C71a.Cert_04
public import C71a.Cert_05
public import C71a.Cert_06
public import C71a.Cert_07
public import C71a.Cert_08
public import C71a.Cert_09
public import C71a.Cert_10
public import C71a.Cert_11
public import C71a.Cert_12
public import C71a.Cert_13
public import C71a.Cert_14
public import C71a.Cert_15
public import C71a.Cert_16
public import C71a.Cert_17
public import C71a.Cert_18
public import C71a.Cert_19
public import C71a.Cert_20
public import C71a.Cert_21
public import C71a.Cert_22
public import C71a.Cert_23
public import C71a.Cert_24
public import C71a.Cert_25
public import C71a.Cert_26
public import C71a.Cert_27
public import C71a.Cert_28
public import C71a.Cert_29
public import C71a.Cert_30
public import C71a.Cert_31
public import C71a.Cert_32
public import C71a.Cert_33
public import C71a.Cert_34
public import C71a.Cert_35

@[expose] public section

namespace C71a

lemma ok_S_ZERO : ValidState S_ZERO := validState_zero
lemma ok_T0_1 : ValidState T0_1 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_S_ZERO trivial trivial trivial ck_T0_1
lemma ok_T0_2 : ValidState T0_2 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_1 trivial trivial trivial ck_T0_2
lemma ok_T0_3 : ValidState T0_3 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_2 trivial trivial trivial ck_T0_3
lemma ok_T0_4 : ValidState T0_4 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_3 trivial trivial trivial ck_T0_4
lemma ok_T0_5 : ValidState T0_5 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_4 trivial trivial trivial ck_T0_5
lemma ok_T0_6 : ValidState T0_6 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_5 trivial trivial trivial ck_T0_6
lemma ok_T0_7 : ValidState T0_7 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_6 trivial trivial trivial ck_T0_7
lemma ok_T0_8 : ValidState T0_8 := validState_joint (e0 := none) (e1 := none) (e2 := none) env_ok ok_T0_7 trivial trivial trivial ck_T0_8
lemma ok_T1_1 : ValidState T1_1 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_S_ZERO ok_T0_8 trivial ok_T0_3 ck_T1_1
lemma ok_T1_2 : ValidState T1_2 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_1 ok_T0_8 trivial ok_T0_3 ck_T1_2
lemma ok_T1_3 : ValidState T1_3 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_2 ok_T0_8 trivial ok_T0_3 ck_T1_3
lemma ok_T1_4 : ValidState T1_4 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_3 ok_T0_8 trivial ok_T0_3 ck_T1_4
lemma ok_T1_5 : ValidState T1_5 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_4 ok_T0_8 trivial ok_T0_3 ck_T1_5
lemma ok_T1_6 : ValidState T1_6 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_5 ok_T0_8 trivial ok_T0_3 ck_T1_6
lemma ok_T1_7 : ValidState T1_7 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_6 ok_T0_8 trivial ok_T0_3 ck_T1_7
lemma ok_T1_8 : ValidState T1_8 := validState_joint (e0 := some T0_8) (e1 := none) (e2 := some T0_3) env_ok ok_T1_7 ok_T0_8 trivial ok_T0_3 ck_T1_8
lemma ok_T2_1 : ValidState T2_1 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_S_ZERO ok_T1_8 trivial ok_T1_4 ck_T2_1
lemma ok_T2_2 : ValidState T2_2 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_T2_1 ok_T1_8 trivial ok_T1_4 ck_T2_2
lemma ok_T2_3 : ValidState T2_3 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_T2_2 ok_T1_8 trivial ok_T1_4 ck_T2_3
lemma ok_T2_4 : ValidState T2_4 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_T2_3 ok_T1_8 trivial ok_T1_4 ck_T2_4
lemma ok_T2_5 : ValidState T2_5 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_T2_4 ok_T1_8 trivial ok_T1_4 ck_T2_5
lemma ok_T2_6 : ValidState T2_6 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_T2_5 ok_T1_8 trivial ok_T1_4 ck_T2_6
lemma ok_T2_7 : ValidState T2_7 := validState_joint (e0 := some T1_8) (e1 := none) (e2 := some T1_4) env_ok ok_T2_6 ok_T1_8 trivial ok_T1_4 ck_T2_7
lemma ok_T3_1 : ValidState T3_1 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_S_ZERO ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_1
lemma ok_T3_2 : ValidState T3_2 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_T3_1 ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_2
lemma ok_T3_3 : ValidState T3_3 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_T3_2 ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_3
lemma ok_T3_4 : ValidState T3_4 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_T3_3 ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_4
lemma ok_T3_5 : ValidState T3_5 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_T3_4 ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_5
lemma ok_T3_6 : ValidState T3_6 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_T3_5 ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_6
lemma ok_T3_7 : ValidState T3_7 := validState_joint (e0 := some T2_7) (e1 := some T2_4) (e2 := some T2_3) env_ok ok_T3_6 ok_T2_7 ok_T2_4 ok_T2_3 ck_T3_7
lemma ok_T4_1 : ValidState T4_1 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_S_ZERO ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_1
lemma ok_T4_2 : ValidState T4_2 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_T4_1 ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_2
lemma ok_T4_3 : ValidState T4_3 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_T4_2 ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_3
lemma ok_T4_4 : ValidState T4_4 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_T4_3 ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_4
lemma ok_T4_5 : ValidState T4_5 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_T4_4 ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_5
lemma ok_T4_6 : ValidState T4_6 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_T4_5 ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_6
lemma ok_T4_7 : ValidState T4_7 := validState_joint (e0 := some T3_7) (e1 := some T3_4) (e2 := some T3_4) env_ok ok_T4_6 ok_T3_7 ok_T3_4 ok_T3_4 ck_T4_7
lemma ok_T5_1 : ValidState T5_1 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_S_ZERO ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_1
lemma ok_T5_2 : ValidState T5_2 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_T5_1 ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_2
lemma ok_T5_3 : ValidState T5_3 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_T5_2 ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_3
lemma ok_T5_4 : ValidState T5_4 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_T5_3 ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_4
lemma ok_T5_5 : ValidState T5_5 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_T5_4 ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_5
lemma ok_T5_6 : ValidState T5_6 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_T5_5 ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_6
lemma ok_T5_7 : ValidState T5_7 := validState_joint (e0 := some T4_7) (e1 := some T4_3) (e2 := some T4_3) env_ok ok_T5_6 ok_T4_7 ok_T4_3 ok_T4_3 ck_T5_7
lemma ok_T6_1 : ValidState T6_1 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_S_ZERO ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_1
lemma ok_T6_2 : ValidState T6_2 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_T6_1 ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_2
lemma ok_T6_3 : ValidState T6_3 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_T6_2 ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_3
lemma ok_T6_4 : ValidState T6_4 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_T6_3 ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_4
lemma ok_T6_5 : ValidState T6_5 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_T6_4 ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_5
lemma ok_T6_6 : ValidState T6_6 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_T6_5 ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_6
lemma ok_T6_7 : ValidState T6_7 := validState_joint (e0 := some T5_7) (e1 := some T5_3) (e2 := some T5_3) env_ok ok_T6_6 ok_T5_7 ok_T5_3 ok_T5_3 ck_T6_7
lemma ok_T7_1 : ValidState T7_1 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_S_ZERO ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_1
lemma ok_T7_2 : ValidState T7_2 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_T7_1 ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_2
lemma ok_T7_3 : ValidState T7_3 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_T7_2 ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_3
lemma ok_T7_4 : ValidState T7_4 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_T7_3 ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_4
lemma ok_T7_5 : ValidState T7_5 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_T7_4 ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_5
lemma ok_T7_6 : ValidState T7_6 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_T7_5 ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_6
lemma ok_T7_7 : ValidState T7_7 := validState_joint (e0 := some T6_7) (e1 := some T6_4) (e2 := some T6_4) env_ok ok_T7_6 ok_T6_7 ok_T6_4 ok_T6_4 ck_T7_7
lemma ok_T8_1 : ValidState T8_1 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_S_ZERO ok_T7_7 trivial ok_T7_4 ck_T8_1
lemma ok_T8_2 : ValidState T8_2 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_1 ok_T7_7 trivial ok_T7_4 ck_T8_2
lemma ok_T8_3 : ValidState T8_3 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_2 ok_T7_7 trivial ok_T7_4 ck_T8_3
lemma ok_T8_4 : ValidState T8_4 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_3 ok_T7_7 trivial ok_T7_4 ck_T8_4
lemma ok_T8_5 : ValidState T8_5 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_4 ok_T7_7 trivial ok_T7_4 ck_T8_5
lemma ok_T8_6 : ValidState T8_6 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_5 ok_T7_7 trivial ok_T7_4 ck_T8_6
lemma ok_T8_7 : ValidState T8_7 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_6 ok_T7_7 trivial ok_T7_4 ck_T8_7
lemma ok_T8_8 : ValidState T8_8 := validState_joint (e0 := some T7_7) (e1 := none) (e2 := some T7_4) env_ok ok_T8_7 ok_T7_7 trivial ok_T7_4 ck_T8_8
lemma ok_ST_L1 : ValidState ST_L1 := validState_expand9 env_ok ok_T8_8 ck_ST_L1
lemma ok_ST_L : ValidState ST_L := validState_expand9 env_ok ok_ST_L1 ck_ST_L
lemma ok_ST_H1 : ValidState ST_H1 := validState_expand9 env_ok ok_T8_7 ck_ST_H1
lemma ok_ST_H2 : ValidState ST_H2 := validState_expand9 env_ok ok_ST_H1 ck_ST_H2
lemma ok_ST_H : ValidState ST_H := validState_expand9 env_ok ok_ST_H2 ck_ST_H
lemma branchL_ok : checkBranch ST_L B_LO_I B_MID_I = true := by decide +kernel
lemma branchH_ok : checkBranch ST_H B_MID_I B_HI_I = true := by decide +kernel

end C71a

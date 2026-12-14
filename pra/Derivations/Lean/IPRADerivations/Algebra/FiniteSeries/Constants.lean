import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Constant series and powers by primitive recursion -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def jetConst (q F N X : PTm n) := sequence constantBody N (constantData q F X)
omit [Coefficients] in
ipra_subst jetConst [subst_sequence,subst_constantData]

def jetUnit (q F R S N : PTm n) := jetConst q F N (coeffUnit q F R S)
omit [Coefficients] in
ipra_subst jetUnit [subst_jetConst,subst_coeffUnit]

theorem jet_const_mul (q F R S N X A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetConst q F N X) A ≐ jetAct q F R S N X A := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hm] with [hq] using [subst_productData,subst_jetConst,subst_jetActData]
  ipra_scope m sh Δ shifting [q,F,R,S,X,A]
  refine (product_at _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  have same : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 jetEntry (var 0) (Syn.shift A') ≐ inst2 jetEntry (var 0) (Syn.shift A')) := by
    ipra_enter [_hi]
    exact .eqRefl _
  refine (cauchy_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (jet_read constantBody _ _ _ hm) same).eqTrans ?_
  exact (cauchy_constant jetEntry q' F' R' S' X' A' m hq).eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_entry _ _))

private theorem unit_coefficient (q F R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := coeffUnit q F R S
    let v := inst2 constantBody i (constantData q F U)
    Γ ⊢[PRAAx] coeffMul q F R S U v ≐ v := by
  intro U v
  unfold v
  ipra_cases (zero_or_succ i) as [z,s] with [hq,hF,hR]
  · ipra_rw [z,constant_zero] using [subst_coeffMul,subst_inst2]
    exact unit_square q F R S hq hF hR
  · ipra_rw [s,constant_succ] using [subst_coeffMul,subst_inst2]
    exact empty_product _ _ _ _ _

theorem jet_unit_square (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let u := jetUnit q F R S N
    Γ ⊢[PRAAx] jetMul q F R S N u u ≐ u := by
  refine (jet_const_mul _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetActData,subst_jetUnit,subst_constantData,
    subst_coeffUnit,pw]
  ipra_scope i sh Δ shifting [q,F,R,S]
  exact (jet_act_body _ _ _ _ _ _ _).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode constantBody hi)).eqTrans
      (unit_coefficient q' F' R' S' i hq hF hR))

theorem jet_unit_one (q F R S N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetScale q F N one (jetUnit q F R S N) ≐ jetUnit q F R S N := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetScaleData,subst_jetUnit,subst_constantData,
    subst_coeffUnit,pw]
  ipra_scope i sh Δ shifting [q,F,R,S]
  have h := unit_coefficient q' F' R' S' i hq hF hR
  refine (jet_scale_body _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((sequence_decode constantBody hi).eqTrans h.eqSymm)).eqTrans ?_
  exact (one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans h

theorem jet_act_congr (q F R S N : PTm n) {X Y A B : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ Y) (hA : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] jetAct q F R S N X A ≐ jetAct q F R S N Y B := by
  ipra_congr (jetAct (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [.eqRefl q,.eqRefl F,.eqRefl R,.eqRefl S,.eqRefl N,hX,hA]

theorem jet_act_mul (q F R S N X A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetAct q F R S N X A) B ≐
      jetAct q F R S N X (jetMul q F R S N A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_congr q F R S N (jet_const_mul q F R S N X A pos).eqSymm (.eqRefl B)).eqTrans ?_
  exact (jet_mul_assoc q F R S N _ A B hq hF hR).eqTrans (jet_const_mul q F R S N X _ pos)

theorem jet_act_pair (q F R S N X Y A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetAct q F R S N X (jetAct q F R S N Y A) ≐
      jetAct q F R S N (coeffMul q F R S X Y) A := by
  apply sequence_congr_bounded jetActBody jetActBody
  ipra_enter [hi] with [hq,hF,hR] using [subst_jetActData,subst_jetAct,subst_coeffMul,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,N,X,Y,A]
  refine (jet_act_body _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_act_body _ _ _ _ _ _ _).eqSymm)
  exact (mul_pair_congr _ _ _ _ (.eqRefl X') (jet_act_at q' F' R' S' N' Y' A' i hi)).eqTrans
    (coeff_mul_assoc q' F' R' S' _ _ _ hq hF hR).eqSymm

private def start : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  jetUnit (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT (var 0)))

private def step : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (var 1) (sndT c)

/-- Compute every retained coefficient at once so each recursion
step reads a complete table for the previous exponent. -/
def jetPower (q F R S N A m : PTm n) :=
  ap2 (rec2 start step) m (productData q F R S N A)
omit [Coefficients] in
ipra_subst jetPower [subst_ap2,subst_productData]

theorem jet_power_zero (q F R S N A : PTm n) :
    Γ ⊢[PRAAx] jetPower q F R S N A zero ≐ jetUnit q F R S N := by
  refine (rec2_zero start step _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (productData q F R S N A) ≐ _
  ipra_eval [inst1,start,productData,subst_jetUnit]

theorem jet_power_succ (q F R S N A m : PTm n) :
    Γ ⊢[PRAAx] jetPower q F R S N A (succ m) ≐ jetMul q F R S N (jetPower q F R S N A m) A := by
  refine (rec2_succ start step m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step m (jetPower q F R S N A m) (productData q F R S N A) ≐ _
  ipra_eval [step,productData,subst_jetMul]

theorem jet_power_succ_at (q F R S N A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetPower q F R S N A (succ m)) i ≐
      cauchy jetEntry jetEntry q F R S (jetPower q F R S N A m) A i :=
  (entry_congr (jet_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (jet_mul_at _ _ _ _ _ _ _ _ hi)

theorem jet_power_unit (q F R S N A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetUnit q F R S N) (jetPower q F R S N A m) ≐
      jetPower q F R S N A m := by
  ipra_induct m using [subst_jetMul,subst_jetUnit,subst_jetPower]
  · ipra_rw [jet_power_zero] using [subst_jetMul]
    exact jet_unit_square q F R S N hq hF hR
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetMul,subst_jetUnit,subst_jetPower]
    ipra_rw [jet_power_succ] using [subst_jetMul]
    exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))

theorem jet_power_add (q F R S N A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N A (i+j) ≐
      jetMul q F R S N (jetPower q F R S N A i) (jetPower q F R S N A j) := by
  ipra_induct j using [subst_jetPower,subst_jetMul]
  · ipra_rw [add_zero,jet_power_zero] using [subst_jetPower,subst_jetMul]
    exact (jet_power_unit _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (jet_mul_comm _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetMul]
    ipra_rw [add_succ,jet_power_succ,jet_power_succ,ih] using [subst_jetPower,subst_jetMul]
    exact jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR

private theorem jet_act_mul_right (q F R S N A X B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetMul q F R S N A (jetAct q F R S N X B) ≐
      jetAct q F R S N X (jetMul q F R S N A B) := by
  have pos := le_trans Common.one_le_two hq
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans ((jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  exact jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_mul_comm _ _ _ _ _ _ _ pos hF)

theorem jet_act_power (q F R S N X A j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] jetPower q F R S N (jetAct q F R S N X A) j ≐
      jetAct q F R S N (coeffPower q F R S X j) (jetPower q F R S N A j) := by
  ipra_induct j using [subst_jetPower,subst_jetAct,subst_coeffPower]
  · refine (jet_power_zero _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (jet_act_congr _ _ _ _ _ (coeff_power_zero _ _ _ _ _) (jet_power_zero _ _ _ _ _ _)).eqSymm)
    exact (jet_unit_square q F R S N hq hF hR).eqSymm.eqTrans
      (jet_const_mul q F R S N _ _ (le_trans Common.one_le_two hq))
  · ipra_step [ih] with [hq,hF,hR] using [subst_jetPower,subst_jetAct,subst_coeffPower,pw]
    refine (jet_power_succ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
      (jet_act_congr _ _ _ _ _ (coeff_power_succ _ _ _ _ _ _) (jet_power_succ _ _ _ _ _ _ _)).eqSymm)
    refine (jet_mul_congr _ _ _ _ _ ih (.eqRefl _)).eqTrans
      ((jet_act_mul _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_)
    exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (jet_act_mul_right _ _ _ _ _ _ _ _ hq hF hR)).eqTrans
      (jet_act_pair _ _ _ _ _ _ _ _ hq hF hR)

#print axioms jet_const_mul
#print axioms jet_unit_square
#print axioms jet_unit_one
#print axioms jet_act_congr
#print axioms jet_act_mul
#print axioms jet_act_pair
#print axioms jet_power_zero
#print axioms jet_power_succ
#print axioms jet_power_succ_at
#print axioms jet_power_unit
#print axioms jet_power_add
#print axioms jet_act_power

end LeanProofs.IPRA.Algebra.FiniteSeries

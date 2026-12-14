import IPRADerivations.Algebra.DividedPowers.OrdinaryRing
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient
import IPRADerivations.Algebra.FiniteSeries.UnitQuotient

/-! # Invert a series with constant term one in the ordinary table ring

Reduce the input first so that multiplication by the unit fixes
its code. The exponent q^N − 1 then gives an inverse. In particular
the denominator 1 − xz is invertible whenever x has zero constant
term, with no condition on the other factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def inverseUnit (q F R S N T : PTm n) :=
  jetPower q F R S N (jetAct q F R S N (coeffUnit q F R S) T) (pred (pw q N))
omit [Coefficients] in
ipra_subst inverseUnit [subst_jetPower,subst_jetAct,subst_coeffUnit,pw]

def inverseProduct (q F R S N x z : PTm n) :=
  inverseUnit q F R S N
    (jetAdd q F N (jetUnit q F R S N) (jetScale q F N (pred q) (jetMul q F R S N x z)))
omit [Coefficients] in
ipra_subst inverseProduct [subst_inverseUnit,subst_jetAdd,subst_jetUnit,subst_jetScale,subst_jetMul]

variable [ModularCoefficients] (c : TableContext Γ)

theorem inverse_unit (T : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (ht : Γ ⊢[PRAAx] entry T zero ≐ coeffUnit c.q c.F c.R c.S) :
    ofJet c (inverseUnit c.q c.F c.R c.S c.N T) * ofJet c T = 1 := by
  have pos := table_modulus_pos c
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  have init := (jet_act_at c.q c.F c.R c.S c.N (coeffUnit c.q c.F c.R c.S) T zero hn).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) ht).eqTrans sq)
  have fixed := (jet_mul_comm _ _ _ _ _ (reduceTable c T) (jetUnit c.q c.F c.R c.S c.N) pos c.hF).eqTrans
    ((jet_const_mul _ _ _ _ _ _ _ pos).eqTrans (reduce_table_twice c T))
  refine Eq.trans (congrArg (ofJet c (inverseUnit c.q c.F c.R c.S c.N T) * ·) (of_jet_reduced c T).symm) ?_
  exact of_jet_congr c (jet_inverse_power_mul _ _ _ _ _ _ c.hq c.hF c.hR fixed init)

theorem inverse_product (x z : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hx : Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) :
    ofJet c (inverseProduct c.q c.F c.R c.S c.N x z) * (1 - ofJet c x * ofJet c z) = 1 := by
  let p := jetMul c.q c.F c.R c.S c.N x z
  let t := jetAdd c.q c.F c.N (jetUnit c.q c.F c.R c.S c.N) (jetScale c.q c.F c.N (pred c.q) p)
  have pos := table_modulus_pos c
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  have prod := (jet_mul_at_zero _ _ c.R c.S _ x z pos hn).eqTrans
    ((mul_pair_congr _ _ _ _ hx (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
  have neg := (jet_scale_at c.q c.F c.N (pred c.q) p zero hn).eqTrans
    ((scalar_right_congr _ _ _ prod).eqTrans (scalar_zero_vec _ _ _))
  rw [sub_eq_add_neg]
  refine inverse_unit c t hn ?_
  refine (jet_add_at _ _ _ _ _ zero hn).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
  exact (sum_congr _ _ neg ((jet_unit_at_zero _ _ _ _ _ hn).eqTrans sq.eqSymm)).eqTrans
    ((zero_add_product _ _ _ _ _ _ pos).eqTrans sq)

#print axioms subst_inverseUnit
#print axioms subst_inverseProduct
#print axioms inverse_unit
#print axioms inverse_product

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

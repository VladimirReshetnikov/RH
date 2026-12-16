import IPRADerivations.Algebra.DividedPowers.ScalarActionMap
import IPRADerivations.Algebra.DividedPowers.TranslatedScalarAction
import IPRADerivations.Algebra.DividedPowers.TranslatedFrobeniusAction
import IPRADerivations.Algebra.FiniteSeries.EvaluationHom
import IPRADerivations.Algebra.FiniteSeries.CoordinateScalarMap
import IPRADerivations.Algebra.FiniteSeries.PackedMonicProjection
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction

/-! # Transport of the leading row of a multiplication polynomial

The coefficient of the leading term is scalar. A calculation in
a small monic algebra therefore transfers to every realization
of its defining root. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared
open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation residue_relation_lt)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients CoordinateCoefficients MonicCoefficients PackedMonicCoefficients OrdinaryRing

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

def scalarLeading (q F R S d a m i b : PTm n) :=
  let A := scalarAction q F R S d a m
  lt i (succ d) ⟶ jetVanish q F (succ d) A i ⋏ entry A i ≐ coeffScalar q F R S b

omit [Coefficients] [ModularCoefficients] [CoordinateCoefficients] in
ipra_subst scalarLeading [subst_scalarAction,subst_jetVanish,subst_entry,subst_coeffScalar]

theorem map_scalar_value (f : PTm 2) (Q D R S p I r s x b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hp : Γ ⊢[PRAAx] le one p)
    (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (coeffScalar Q D R S b) x ≐ coeffScalar p I r s b := by
  have nat := hom_nat_scale_of_coeff_hom f _ _ _ _ _ _ _ _ _ hQ hp hom
  exact (coeff_map_scale _ _ _ _ _ _ _ _ _ (hom_nat_scale_at _ _ _ _ _ _ b nat)).eqTrans
    (scalar_right_congr _ _ _ hom.andE₂.andE₁)

theorem scalar_leading_map (c t : TableContext Γ) (f : PTm 2) (x a m i b : PTm n)
    (hom : Γ ⊢[PRAAx] coeffHom f c.q c.F c.R c.S t.q t.F t.R t.S x)
    (lead : Γ ⊢[PRAAx] scalarLeading c.q c.F c.R c.S c.N a m i b) :
    Γ ⊢[PRAAx] scalarLeading t.q t.F t.R t.S c.N (inst2 f a x) m i b := by
  have eq := scalar_action_map c t f x a m hom
  have scalar := map_scalar_value f _ _ _ _ _ _ _ _ _ b (table_modulus_pos c) (table_modulus_pos t) hom
  refine .impI ?_
  have hi : lt i (succ c.N) :: Γ ⊢[PRAAx] lt i (succ c.N) := .hyp0
  have rows := lead.wk.impE hi
  have low := jet_map_vanish _ _ _ _ _ _ _ _ _ _ _ _ _ hom.wk rows.andE₁
  ipra_rw [eq.wk] at low using [subst_jetVanish]
  refine .andI low ((entry_congr eq.wk.eqSymm (.eqRefl _)).eqTrans ?_)
  exact (jet_map_at f _ _ _ _ hi).eqTrans
    ((congrInst2 f rows.andE₂ (.eqRefl _)).eqTrans scalar.wk)

theorem scalar_leading_root [MonicCoefficients] (p F R S d a m i b e C : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw p F)) (he : Γ ⊢[PRAAx] le two e)
    (fixed : Γ ⊢[PRAAx] coeffMul p F R S (coeffUnit p F R S) a ≐ a)
    (root : Γ ⊢[PRAAx] coeffPower p F R S a e ≐ coeffScalar p F R S C)
    (lead : Γ ⊢[PRAAx] scalarLeading p e (weightedRoot p C one) zero d (basis p e one) m i b) :
    Γ ⊢[PRAAx] scalarLeading p F R S d a m i b := by
  have pos := le_trans Common.one_le_two hp
  have norm := coeff_unit_one p F R S hp hF hR
  have hom := monic_eval_weighted_hom p C e zero one F R S a hp he hF hR
    (root.eqTrans (scalar_right_congr p F C norm.eqSymm))
  have gen : Γ ⊢[PRAAx] inst2 packedEvalBody (basis p e one) (packedEvalData p F R S a e) ≐ a := by
    refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ((monic_eval_basis _ _ _ _ _ _ _ hp hF hR he).eqTrans ?_)
    exact (coeff_power_succ _ _ _ _ _ zero).eqTrans
      ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans fixed)
  let c : TableContext Γ := ⟨p,e,weightedRoot p C one,zero,d,hp,le_trans Common.one_le_two he,
    weighted_root_lt _ _ _ _ pos (le_trans Common.one_le_two he)⟩
  let t : TableContext Γ := ⟨p,F,R,S,d,hp,hF,hR⟩
  have lifted := scalar_leading_map c t _ _ _ _ _ _ hom lead
  ipra_rw [gen] at lifted using [subst_scalarLeading]
  exact lifted

#print axioms scalar_leading_root
#print axioms scalar_leading_map

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

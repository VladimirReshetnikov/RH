import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTrace
import IPRADerivations.Foundations.LeastExponent

/-! # Unary programs for the moving trace order

The table entries, scale, dimension and trace weight computed after
instantiation are the same terms as the corresponding instantiated
programs. This lets the point comparison use a single parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent subst_leastExponent)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (coefficient subst_coefficient)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod placePeriodExponent)
open RationalMetricGraph (subst_tensorBasis subst_simpleTensor)
open Totient (phi)

variable {n m : ℕ}

private theorem subst_field (σ : Fin n → PTm m) (X : PTm n) :
    Syn.subst σ (fieldExponent X) = fieldExponent (Syn.subst σ X) := by
  change Syn.subst σ (num 22 * leastExponent (num 4) X) =
    num 22 * leastExponent (num 4) (Syn.subst σ X)
  simp only [PTm.subst_mul,PTm.subst_num,subst_leastExponent]

private theorem subst_period (σ : Fin n → PTm m) (s : PTm n) :
    Syn.subst σ (placePeriodExponent s) = placePeriodExponent (Syn.subst σ s) := by
  change Syn.subst σ (leastExponent (num 3) (succ (num 27*s))) =
    leastExponent (num 3) (succ (num 27*Syn.subst σ s))
  simp only [subst_leastExponent,PTm.subst_succ,PTm.subst_mul,PTm.subst_num]

private theorem subst_count (σ : Fin n → PTm m) (X : PTm n) :
    Syn.subst σ (fullCount (num 18480) X) = fullCount (num 18480) (Syn.subst σ X) := by
  simp only [fullCount,phi,conductor,placePeriod,pw,subst_ap2,subst_period,subst_field,
    PTm.subst_num,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]

local macro "moving_projection" : tactic => `(tactic|
  simp only [inst1,atLevel,OrdinaryTraceExtension.tables,OrdinaryTraceExtension.oddPart,
    RationalMetricGraph.TraceOrder.tensor,RationalMetricGraph.TraceOrder.binary,
    RationalMetricGraph.TraceOrder.cyclotomic,RationalQuadratic.certificate,RationalQuadratic.tables,
    binaryIndex,ternaryIndex,subst_field,subst_period,subst_coefficient,pw,subst_ap2,
    PTm.subst_num,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
    subst_tensorBasis,RationalNegacyclic.subst_basis,RationalCyclotomic.subst_basis,
    RationalQuadratic.subst_basis,subst_simpleTensor,RationalStarAlgebraTraceForm.subst_stdCol,
    RationalKroneckerProduct.subst_matKron,RationalNegacyclic.subst_conjugation,
    RationalCyclotomic.subst_conjugation,RationalQuadratic.subst_conjugation])

theorem inst1_E (d X : PTm 1) (y : PTm n) :
    inst1 (atLevel d X).E y = (atLevel (inst1 d y) (inst1 X y)).E := by moving_projection

theorem inst1_a (d X : PTm 1) (y : PTm n) :
    inst1 (atLevel d X).a y = (atLevel (inst1 d y) (inst1 X y)).a := by moving_projection

theorem inst1_C (d X : PTm 1) (y : PTm n) :
    inst1 (atLevel d X).C y = (atLevel (inst1 d y) (inst1 X y)).C := by moving_projection

theorem inst1_scale (d X : PTm 1) (y : PTm n) :
    inst1 (atLevel d X).scale y = (atLevel (inst1 d y) (inst1 X y)).scale := by moving_projection

theorem inst1_dimension (X : PTm 1) (y : PTm n) :
    inst1 (two*fullCount (num 18480) X) y = two*fullCount (num 18480) (inst1 X y) := by
  simp only [inst1,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,subst_count]

theorem inst1_weight (d X : PTm 1) (y : PTm n) :
    inst1 (fullCount (num 18480) X * fullCount (num 18480) X * (two+two*coefficient d)) y =
      fullCount (num 18480) (inst1 X y) * fullCount (num 18480) (inst1 X y) *
        (two+two*coefficient (inst1 d y)) := by
  simp only [inst1,PTm.subst_mul,PTm.subst_add,two,one,PTm.subst_succ,PTm.subst_zero,subst_count,subst_coefficient]

#print axioms inst1_E
#print axioms inst1_a
#print axioms inst1_C
#print axioms inst1_scale
#print axioms inst1_dimension
#print axioms inst1_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendColumn

/-! Rejected words contribute zero for arbitrary rational weights, including an empty grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr multiply_commutative)
open RationalFiniteFubini (column)
open GaussianRationalFubini (column_entry)
open TerminalJetChain (first first_at)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)
open TerminalJetExponential (multiply_zero_right)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem inactive (T L v : PTm 1) (Z W : PTm 2)
    (bad : a.fullFits v ∉ theory M x) :
    (inst2 (averaged (retained T a.records a.Q Z) W L) v (var 0) ≐ scalarZero) ∈ theory M x := by
  rw [averaged_at,slot_inst]
  have off : neg (retainedFits a.Q a.fullBase a.records v) ∈ theory M x := bad
  have h : (column (first W (retained T a.records a.Q Z)) v L (var 0) ≐
      scaledSum W L scalarZero (var 0)) ∈ theory M x := by
    refine sum_in_model _ _ _ _ _ ?_
    intro t _ht
    refine of_derivation (ipra_uses [off]) ?_
    refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
    rw [first_at,retained_at]
    refine Prf.eqTrans ?_ (multiply_commutative _ _)
    exact multiply_congr (.eqRefl _) ((congrFst ((qmul_congr (.eqRefl _)
      (MinorSource.scalar_bad a.records _ a.Q v Prf.hyp0)).eqTrans (qmul_zero_right _))).eqTrans
        RationalGaussianRealPart.real_zero)
  exact of_derivation (ipra_uses [h]) (Prf.hyp0.eqTrans ((sum_homogeneous _ _ _ _).eqTrans
    ((multiply_commutative _ _).eqTrans (multiply_zero_right _))))

#print axioms inactive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

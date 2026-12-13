import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientTerms

/-! Collapse a grid column using the compact action of all retained fillings. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorLift (gate subst_gate subst_spaced kernel subst_kernel)
open MinorSite (localLeft subst_localLeft polynomial subst_polynomial subst_degree)
open GaussianRationalFubini (rowBody columnBody row_entry column_entry rowSumBody columnSumBody
  row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalFiniteSum (multiply_body_at)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorSite (diagram subst_diagram radix subst_radix count subst_count action subst_action)
open TerminalFillingProductAction (fillingValid subst_fillingValid compactActionData
  subst_compactActionData subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stencil_column (W j U X D s u : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid (diagram D s) (count D s)) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column stencilBody u (retainedSize D s) (interpolationData W j U X D s) ≐
      inst2 interpolationBody u (interpolationData W j U X D s) := by
  let c := count D s
  let A := action (entry X s) (diagram D s) (radix D s) c (gridPoint u)
  have obs : Γ ⊢[PRAAx] observation X D s u ≐
      GaussianRationalFiniteSum.sum MinorSubst.compactBody (retainedSize D s) (compactActionData A c) :=
    (MinorSubst.compact_action _ _ (MinorSite.action_valid _ _ _ _ _ hd)).eqTrans
      (GaussianRationalFiniteSum.sum_index_congr MinorSubst.compactBody
        (MinorSite.action_count _ _ _ _ _) (.eqRefl _))
  refine Prf.eqTrans ?_ (interpolation_body_at W j U X D s u).eqSymm
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) obs.eqSymm)
  refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody stencilBody) _ _ _ _ ?_
  unfold A c
  ipra_enter [hi] with [hd] using [subst_interpolationData,subst_pairT,subst_kernel,subst_action,
    subst_compactActionData,subst_gridPoint,subst_diagram,subst_count,subst_radix,subst_retainedSize,
    subst_fillingValid,subst_entry]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((stencil_at _ _ _ _ _ _ _ _).eqTrans
    ((stencil_exchange _ _ _ _ _ _ _ _).eqTrans ?_))
  refine Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm
  refine qmul_congr (.eqRefl _) (Prf.eqTrans ?_ (MinorSite.summand _ _ _ _ _ _ hd hi).eqSymm)
  exact qmul_congr (.eqRefl _) (TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _)

#print axioms stencil_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

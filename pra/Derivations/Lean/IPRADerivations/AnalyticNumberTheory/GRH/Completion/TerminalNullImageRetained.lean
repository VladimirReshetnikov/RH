import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageWeight

/-! Gather the fixed direction factor and right minor into the coefficient of each retained left filling. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalFiniteSum (sum subst_sum sum_multiply multiplyBody multiply_body_at)
open GaussianRationalMonicReduction (evaluate_congr)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open MinorSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sample_piece (b z Q N m S V r Y a i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] inst2 (multiplyBody pairedBody) i
      (pairT a (pairedData (powerSites b z Q N m) Y m S V r)) ≐
      inst2 (samples weight) i
        (pairT z (data (family false N m S V r) b r (weightData Y m S V r a))) := by
  refine (multiply_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) (paired_at _ _ _ _ _ _ _)).eqTrans ?_)
  refine Prf.eqTrans ?_ ((sample_at _ _ _ _ _ _ _).eqTrans
    (qmul_congr (weight_at _ _ _ _ _ _ _) (.eqRefl _))).eqSymm
  refine (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans ?_)
  exact qmul_congr (.eqRefl _) (left_at _ _ _ _ _ _ _ _ _ layout fits hi)

theorem retained_samples (b z Q N m S V r Y a : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] qmul a (retainedSum (powerSites b z Q N m) Y m S V r) ≐
      sum (samples weight) (wordCount m V r)
        (pairT z (data (family false N m S V r) b r (weightData Y m S V r a))) := by
  refine (sum_multiply pairedBody a _ _).eqSymm.eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [layout,fits] using [subst_pairT,subst_pairedData,subst_powerSites,
    subst_wordCount,subst_data,subst_family,subst_weightData,subst_slotLayout,subst_fitsSource]
  exact sample_piece _ _ _ _ _ _ _ _ _ _ _ layout fits hi

#print axioms sample_piece
#print axioms retained_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

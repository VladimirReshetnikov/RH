import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGramDeterminant

/-! An integral reference Gram block supplies both the canonical
entries and the sign needed to read its determinant as a natural
number. This applies also to redundant rational presentations. -/

set_option autoImplicit false
set_option maxHeartbeats 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianTranslatedNonconstant (subst_recode recode_congr recode_eq)
open GaussianPositiveRealArithmetic (positive_congr)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SpreadOrthogonalProjector (gram subst_gram product_canonical)
open SpreadMatrixTrace (same subst_same read)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIdentity (normal)
open SpreadNeighborRankWeights.Program (referenceTests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normal_of_gram {C A b m : PTm n} (h : Γ ⊢[PRAAx] same C (gram A b m) m m) :
    Γ ⊢[PRAAx] normal C m := by
  ipra_enter [hi,hj] with [h] using [subst_recode,subst_cell,subst_same,subst_gram]
  have e := read h hi hj
  exact (recode_congr e).eqTrans ((recode_eq _ (product_canonical _ _ _ _ _ _ _ hi hj)).eqTrans e.eqSymm)

theorem reference_of_gram (Z : Family) (x A b : PTm n) :
    let C := inst2 Z.reference zero x
    let m := Z.width x
    (Γ ⊢[PRAAx] le one m) →
    (Γ ⊢[PRAAx] integral C m) →
    (Γ ⊢[PRAAx] same C (gram A b m) m m) →
    (Γ ⊢[PRAAx] referenceTests Z.measured x) := by
  intro C m hm i h
  exact Z.reference_of_integral x hm (normal_of_gram h) i
    (positive_congr (SpreadNeighborDeterminantPull.congr h).eqSymm
      (SpreadNeighborGramDeterminant.determinant A b m))

#print axioms reference_of_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceFamily.Family

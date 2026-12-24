import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerField
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLoewnerAndFischer

/-! # The rational order at the base of a cyclotomic tower

In dimension one the determinant of a multiplication matrix equals
its only entry. The order for X + 1 has identity frame and scale one,
so every prime is available for the first extension. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.InductTactics (subst_one)
open GaussianPolynomialDeterminantTerms (cell)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalBlockTriangular (zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalIntegralBlocks (integer_identity)
open RationalLoewnerAndFischer (determinant_one)
open RationalMatrixAlgebra (identityMat)
open RationalNonzero (nonzero_or_rationalEq_zero nonzero_of_rationalEq)
open RationalSingleBlock (one_by_one)
open RationalStarAlgebraTraceForm (isCommRatAlg regRep stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem RationalBlockAlgebraDeterminant.rank_one_field {E a : PTm n}
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a one) : Γ ⊢[PRAAx] isRatField E a one := by
  refine .andI alg ?_
  ipra_enter [] using [subst_one]
  let P := regRep (Syn.shift E) one (var 0)
  ipra_rcases nonzero_or_rationalEq_zero (cell P zero zero) as nz | z
  · exact .orI₂ (nonzero_of_rationalEq nz (determinant_one P))
  · exact .orI₁ (one_by_one (rationalEq_trans z (rationalEq_of_eq
      (zeroMat_at one one zero zero (le_refl one) (le_refl one)).eqSymm)))

#print axioms RationalBlockAlgebraDeterminant.rank_one_field

namespace RationalMetricGraph.TraceOrder

def seed : TraceOrder n :=
  ⟨RationalNegacyclic.basis one, stdCol one zero, RationalNegacyclic.conjugation one,
    one, identityMat one, one, one⟩

theorem Tower.seed (limit : PTm n) : Tower Γ TraceOrder.seed limit := by
  have v : Γ ⊢[PRAAx] (TraceOrder.seed : TraceOrder n).valid :=
    RationalNegacyclic.order (le_refl one)
  refine ⟨v, RationalBlockAlgebraDeterminant.rank_one_field v.andE₂.andE₁.andE₁, ?_, ?_⟩
  · intro p hp
    exact unit_standard hp v.andE₁ rfl
  · intro p hp _
    exact .andI (integer_identity one) (Common.not_dvd_one hp.andE₁)

#print axioms Tower.seed

end RationalMetricGraph.TraceOrder

end LeanProofs.IPRA.Analysis

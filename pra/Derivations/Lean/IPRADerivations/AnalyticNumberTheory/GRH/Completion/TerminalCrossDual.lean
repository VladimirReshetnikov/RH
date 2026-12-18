import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDual
import IPRADerivations.Analysis.Polynomials.Evaluation.RationalPolynomialTableRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGram

/-! # Transport the polynomial dual to the stacked source blocks -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossDual

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_entryDistances entry_distance_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point_bound)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianScalarDeterminant (evaluatedTable subst_evaluatedTable)
open GaussianScalarIdentityDeterminant (identityTable subst_identityTable)
open GaussianScalarRectangularDeterminant (subst_rectangularProduct)
open RationalPolynomialDual (product subst_product)
open RationalPolynomialTableRadius (radius subst_radius cell_bound)
open TerminalCrossStack (stack subst_stack at_stack)
open TerminalRowGramVariation (entriesBounded rowBound)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (subst_weightedAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P Q d b k z R D : PTm n}

theorem bounded_stack (P d b k : PTm n) (rad : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] entriesBounded (stack true P d b k z) b k (radius P d b k R) := by
  unfold entriesBounded rowBound
  ipra_enter [hi,hj] with [rad] using [subst_stack,subst_cell,subst_radius,subst_bounded]
  exact bound_congr (at_stack true _ _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _)
    (point_bound _ _ _ (le_refl _) (cell_bound _ _ rad hi hj))

private theorem read_cross (P Q d b k z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (evaluatedTable (product P Q d b k) k z) i j ≐
      cell (crossGram one (stack true P d b k z) (stack false Q d b k z) b k zero) i j := by
  have e := TerminalCrossGram.entry P Q d b k i j z hi hj
  ipra_rw [one_mul b] at e using [subst_cell,crossGram,subst_rectangularProduct,subst_weightedAdjoint]
  exact e

theorem cross_distance
    (h : Γ ⊢[PRAAx] entryDistances (evaluatedTable (product P Q d b k) k z)
      (identityTable k) k one D) :
    Γ ⊢[PRAAx] entryDistances
      (crossGram one (stack true P d b k z) (stack false Q d b k z) b k zero)
      (identityTable k) k one D := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [h] using [subst_stack,subst_cell,subst_identityTable,crossGram,
    subst_weightedAdjoint,subst_rectangularProduct,subst_entryDistances,subst_evaluatedTable,subst_product]
  exact distance_congr (read_cross _ _ _ _ _ _ _ _ hi hj) (.eqRefl _) (.eqRefl _) (.eqRefl _) (entry_distance_at _ _ _ _ _ _ _ h hi hj)

#print axioms bounded_stack
#print axioms cross_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossDual

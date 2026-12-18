import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianGramReferenceInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairedInverse

/-! The two sampled blocks can be different. If each is
close to the reference frame, their crossed Gram matrix is
close to its ordinary Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCharacteristicFactorBounds (entryDistances rowDistances subst_entryDistances)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarRectangularDeterminant (rectangular_product_lookup subst_rectangularProduct)
open TerminalGeneratorFilling (rect at_cell subst_rect)
open TerminalGeneratorGram (diagonalCost adjoint conjugate subst_diagonalCost)
open TerminalGeneratorProjection (approx transport accumulate multiply)
open TerminalRowMinorGram (crossGram)
open TerminalRowWeightedGram (weightedAdjoint subst_weightedAdjoint weightedGram subst_weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "w" => (one : PTm 2)

theorem cross_entry (P Q Y b m E B R i j : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] rect P Y b m E B R) (q : Γ ⊢[PRAAx] rect Q Y b m E B R)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] approx (cell (crossGram w P Q b m zero) i j)
      (cell (weightedGram w Y b m zero) i j) (diagonalCost b E B) (b*(B*B)) R := by
  refine transport (rectangular_product_lookup (weightedAdjoint w P b m zero) Q b m i j hi hj)
    (right_map_cell (weightedAdjoint w Y b m zero) Y m b m i j hi hj) ?_
  unfold scalarDot diagonalCost
  refine accumulate _ _ _ _ _ _ _ _ hr ?_
  ipra_enter [ht] with [hr,p,q,hi,hj] using [subst_rect,subst_weightedAdjoint,subst_scalarData]
  ipra_scope t sh Δ shifting [P,Y,b,m,i]
  have a := transport (adjoint P' b' m' i' t hi ht) (adjoint Y' b' m' i' t hi ht)
    (conjugate hr (at_cell p ht hi))
  exact transport (scalar_body_at _ _ _ _ _) (scalar_body_at _ _ _ _ _)
    (multiply hr a (at_cell q ht hj))

theorem cross_error (P Q Y b m E B R : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] rect P Y b m E B R) (q : Γ ⊢[PRAAx] rect Q Y b m E B R) :
    Γ ⊢[PRAAx] entryDistances (crossGram w P Q b m zero) (weightedGram w Y b m zero)
      m (diagonalCost b E B) R := by
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [hr,p,q] using [subst_rect,crossGram,subst_rectangularProduct,
    subst_weightedAdjoint,subst_weightedGram,subst_diagonalCost]
  exact (cross_entry _ _ _ _ _ _ _ _ _ _ hr p q hi hj).andE₁

#print axioms cross_entry
#print axioms cross_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

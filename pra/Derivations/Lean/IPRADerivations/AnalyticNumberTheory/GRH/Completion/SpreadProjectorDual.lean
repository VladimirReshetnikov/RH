import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank

/-! Compute the dual frame by applying the inverse Gram table to
the adjoint. The resulting projector fixes every combination of the
frame columns. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta delta_canonical)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode_congr recode_eq)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalMatrixFiniteSums (product_lookup scalar_dot_canonical scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightInverseRank (identityCells identityRow subst_identityRow subst_identityCells)
open GaussianRationalRightMapComposition (right_map_assoc_at left_inverse_map_at)
open GaussianScalarDeterminantFullRank (leftInverse subst_leftInverse left_inverse_entries)
open GaussianScalarIdentityDeterminant (identity_entry_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dual (A M N : PTm n) := rightMap (leftInverse (gram A M N) N) (adjoint A M N) N N M

def projector (A M N : PTm n) := rightMap A (dual A M N) M N M

ipra_subst dual
ipra_subst projector

theorem product_canonical (A B M N K i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] canonical (cell (rightMap A B M N K) i j) :=
  canonical_congr (right_map_cell A B M N K i j hi hj) (scalar_dot_canonical _ _ _ _ _)

theorem dual_at (A M N i j : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (rightMap (dual A M N) A N M N) i j ≐ delta i j := by
  let L := leftInverse (gram A M N) N
  have e := left_inverse_entries (gram A M N) N (TerminalRowWeightedGram.weighted_gram_shape _ _ _ _ _)
    (gram_rank _ _ _ hA ha)
  exact (right_map_assoc_at L (adjoint A M N) A N N M N i j hi hj).eqTrans
    ((right_map_cell L (gram A M N) N N N i j hi hj).eqTrans
      ((product_lookup L _ N i j hi hj).eqSymm.eqTrans (identity_entry_at _ _ _ _ e hi hj)))

theorem dual_identity (A M N : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N) :
    Γ ⊢[PRAAx] identityCells (rightMap (dual A M N) A N M N) N := by
  unfold identityCells
  ipra_enter [hi] with [hA,ha] using [subst_rightMap,subst_dual,subst_shape,subst_rank,subst_identityRow]
  unfold identityRow
  ipra_enter [hj] with [hi,hA,ha] using [subst_rightMap,subst_dual,subst_shape,subst_rank]
  exact (recode_congr (dual_at _ _ _ _ _ hA ha hi hj)).eqTrans (recode_eq _ (delta_canonical _ _))

theorem fixes (A B M N K i j : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] cell (rightMap (projector A M N) (rightMap A B M N K) M M K) i j ≐
      cell (rightMap A B M N K) i j := by
  have h := dual_identity A M N hA ha
  refine (right_map_assoc_at A (dual A M N) (rightMap A B M N K) M N M K i j hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
      (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [h,hj] using [subst_identityCells,subst_scalarData,subst_rightMap,subst_dual]
  have e := left_inverse_map_at _ _ (Syn.shift B) _ _ _ _ _ h ht hj
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) e).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem idempotent (A M N i j : PTm n)
    (hA : Γ ⊢[PRAAx] shape A M N) (ha : Γ ⊢[PRAAx] rank A M N ≐ N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M) :
    let P := projector A M N
    Γ ⊢[PRAAx] cell (rightMap P P M M M) i j ≐ cell P i j :=
  fixes A (dual A M N) M N M i j hA ha hi hj

#print axioms dual_identity
#print axioms idempotent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadOrthogonalProjector

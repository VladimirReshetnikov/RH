import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSeed

/-! An invariant orthogonal projector is an exact packet sum. The equality holds in the coded rational arithmetic, including the denominator cancellation at each entry. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open SpreadGramError (unitFraction subst_unitFraction)
open SpreadPacketAction
open SpreadMatrixTrace (same row)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixTrace (subst_same)
open SpreadOrthogonalProjector (subst_adjoint)
open GaussianRationalRightMapRank (subst_rightMap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem average (r p q : PTm 2) (P G K C y i j : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (hk : Γ ⊢[PRAAx] le one K)
    (a : Γ ⊢[PRAAx] laws r p q G C y)
    (w : Γ ⊢[PRAAx] fixed r P G K C y) (o : Γ ⊢[PRAAx] orthogonal P (K*C))
    (hi : Γ ⊢[PRAAx] lt i (K*C)) (hj : Γ ⊢[PRAAx] lt j (K*C)) :
    Γ ⊢[PRAAx] kernelEntry r (seed P G (K*C)) G K i j y ≐ cell P i j := by
  let x := qmul (unitFraction G) (cell P i j)
  refine Prf.eqTrans ?_ ((constant_sum x G).eqTrans
    ((natScale_as_product G x).eqTrans (cancel G _ hg (canonical_entry _ _ _ _ o hi hj))))
  unfold kernelEntry x
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hk,a,w,hi,hj] using [subst_kernelData,subst_seed,subst_cell,subst_qmul,
    subst_unitFraction,subst_laws,subst_fixed]
  exact seed_term _ _ _ _ _ _ _ _ _ _ _ hk a w hi hj ht

theorem reconstruct (r p q : PTm 2) (P G K C y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (hk : Γ ⊢[PRAAx] le one K)
    (a : Γ ⊢[PRAAx] laws r p q G C y)
    (w : Γ ⊢[PRAAx] fixed r P G K C y) (o : Γ ⊢[PRAAx] orthogonal P (K*C)) :
    Γ ⊢[PRAAx] same (kernel r (seed P G (K*C)) G K C y) P (K*C) (K*C) := by
  unfold same row
  ipra_enter [hi,hj] with [hg,hk,a,w,o] using [subst_kernel,subst_seed,subst_cell,subst_laws,
    subst_fixed,orthogonal,subst_same,subst_adjoint,subst_rightMap]
  exact (kernel_at _ _ _ _ _ _ _ _ hi hj).eqTrans (average _ _ _ _ _ _ _ _ _ _ hg hk a w o hi hj)

#print axioms average
#print axioms reconstruct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianLatticeGeometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality
import IPRADerivations.Core.Chain
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OffsetOrder

/-! # Lifting columns through a Gaussian isometry

If the adjoint preserves the Gram matrix of a family, applying the
isometry recovers it. Only the recovered matrix needs canonical input
entries for literal equality of the codes. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianIsometryLift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalValueEquality (recode_eq_iff_difference_zero)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at canonical_of_same
  rightMap_canonical matId matSub subst_matSub matSub_at matSub_canonical matSub_congr
  adjoint_sub rightMap_sub_left rightMap_sub_right rightMap_id_left)
open SpreadMatrixTrace (same row subst_same read pre post chain flip assoc star reverse_product)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadCodedLatticeGeometry (coded_isometry_zero_of_zero_diag)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X Y J m k r : PTm n}

/-- Testing the difference against the two matrices suffices.
Its Gram matrix is the difference of the two tests. -/
theorem same_of_equal_pairings (cA : Γ ⊢[PRAAx] canonicalCells A m r)
    (cX : Γ ⊢[PRAAx] canonicalCells X m r)
    (ha : Γ ⊢[PRAAx] same (gram A m r) (rightMap (adjoint A m r) X r m r) r r)
    (hx : Γ ⊢[PRAAx] same (rightMap (adjoint X m r) A r m r) (gram X m r) r r) :
    Γ ⊢[PRAAx] same A X m r := by
  let D := matSub A X m r
  let T := adjoint D m r
  have split (V : PTm n) : Γ ⊢[PRAAx] same (rightMap T V r m r)
      (matSub (rightMap (adjoint A m r) V r m r)
        (rightMap (adjoint X m r) V r m r) r r) r r :=
    chain (post V r (adjoint_sub A X m r)) (rightMap_sub_left _ _ _ _ _ _)
  have test := ipra_chain chain with flip [split A,matSub_congr ha hx,← split X]
  unfold same row
  ipra_enter [hi,hj] with [cA,cX,test] using [T,D,subst_canonicalCells,subst_matSub,
    SpreadOrthogonalProjector.subst_adjoint,GaussianRationalRightMapRank.subst_rightMap,subst_same]
  ipra_scope [i,j] sh Δ shifting [A,X,m,r]
  have sq : Δ ⊢[PRAAx] cell (gram (matSub A' X' m' r') m' r') j j ≐ qzero := by
    refine ipra_chain [read (rightMap_sub_right (adjoint (matSub A' X' m' r') m' r') A' X' r' m' r') hj hj,
      matSub_at _ _ _ _ _ _ hj hj, (recode_eq_iff_difference_zero _ _).iffMp ?_]
    exact GaussianTranslatedNonconstant.recode_congr (read test hj hj)
  refine ipra_chain [← recode_eq _ (canonical_at cA hi hj), (recode_eq_iff_difference_zero _ _).iffMpr ?_,
    recode_eq _ (canonical_at cX hi hj)]
  exact ipra_chain [← matSub_at _ _ _ _ _ _ hi hj,
    ← recode_eq _ (canonical_at (matSub_canonical _ _ _ _) hi hj), coded_isometry_zero_of_zero_diag sq hi hj]

/-- Equality of the two Gram matrices suffices, even for dependent columns. -/
theorem lift_of_equal_gram (hJ : Γ ⊢[PRAAx] gram J m k ≐ matId k)
    (eq : Γ ⊢[PRAAx] gram Y k r ≐ gram X m r)
    (h : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) X k m r) Y k r)
    (cX : Γ ⊢[PRAAx] canonicalCells X m r) :
    Γ ⊢[PRAAx] same (rightMap J Y m k r) X m r := by
  let A := rightMap J Y m k r
  have cY := canonical_of_same (flip h) (rightMap_canonical _ _ _ _ _)
  have back : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) A k m r) Y k r := by
    refine chain (flip (assoc _ _ _ _ _ _ _)) ?_
    change Γ ⊢[PRAAx] same (rightMap (gram J m k) Y k k r) Y k r
    ipra_rw [hJ] using [subst_same,GaussianRationalRightMapRank.subst_rightMap]
    exact rightMap_id_left _ _ _ cY
  have pair (V : PTm n) (hv : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) V k m r) Y k r) :
      Γ ⊢[PRAAx] same (rightMap (adjoint A m r) V r m r) (gram Y k r) r r :=
    ipra_chain chain [post V r (reverse_product J Y m k r),
      assoc (adjoint Y k r) (adjoint J m k) V r k m r, pre (adjoint Y k r) r hv]
  refine same_of_equal_pairings (rightMap_canonical _ _ _ _ _) cX (chain (pair A back) (flip (pair X h))) ?_
  have mix := pair X h
  ipra_rw [eq] at mix using [subst_same]
  exact ipra_chain chain with flip [← absorb (adjoint X m r) A r m r,
    ← reverse_product (adjoint A m r) X r m r,star mix,
    reverse_product (adjoint X m r) X r m r,absorb (adjoint X m r) X r m r]

/-- The adjoint takes the unit column X to the unit column Y. -/
theorem lift (hJ : Γ ⊢[PRAAx] gram J m k ≐ matId k)
    (hX : Γ ⊢[PRAAx] gram X m one ≐ matId one)
    (hY : Γ ⊢[PRAAx] gram Y k one ≐ matId one)
    (h : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) X k m one) Y k one)
    (cX : Γ ⊢[PRAAx] canonicalCells X m one) :
    Γ ⊢[PRAAx] same (rightMap J Y m k one) X m one :=
  lift_of_equal_gram hJ (hY.eqTrans hX.eqSymm) h cX

#print axioms same_of_equal_pairings
#print axioms lift_of_equal_gram
#print axioms lift

end LeanProofs.IPRA.Analysis.GaussianIsometryLift

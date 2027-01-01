import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalValueEquality
import IPRADerivations.Core.Chain
import IPRADerivations.Core.OffsetOrder

/-! # Lifting a column through a Gaussian isometry

If the adjoint preserves the squared norm of a column, applying the
isometry recovers it. Only the recovered column needs canonical input
entries for literal equality of the codes. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.GaussianIsometryLift

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalValueEquality (recode_eq_iff_difference_zero)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at canonical_of_same
  rightMap_canonical matId matSub subst_matSub matSub_at matSub_canonical matSub_congr
  adjoint_sub rightMap_sub_left rightMap_sub_right rightMap_id_left)
open SpreadMatrixTrace (same row subst_same read pre post chain flip assoc star reverse_product)
open SpreadNeighborPullAdjoint (absorb)
open SpreadOrthogonalProjector (adjoint gram subst_gram gram_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A X Y J m k : PTm n}

/-- Testing the difference against the two columns suffices.
Its squared norm is the difference of the two tests. -/
theorem same_of_equal_pairings (cA : Γ ⊢[PRAAx] canonicalCells A m one)
    (cX : Γ ⊢[PRAAx] canonicalCells X m one)
    (ha : Γ ⊢[PRAAx] same (gram A m one) (rightMap (adjoint A m one) X one m one) one one)
    (hx : Γ ⊢[PRAAx] same (rightMap (adjoint X m one) A one m one) (gram X m one) one one) :
    Γ ⊢[PRAAx] same A X m one := by
  let D := matSub A X m one
  let T := adjoint D m one
  have split (V : PTm n) : Γ ⊢[PRAAx] same (rightMap T V one m one)
      (matSub (rightMap (adjoint A m one) V one m one)
        (rightMap (adjoint X m one) V one m one) one one) one one :=
    chain (post V one (adjoint_sub A X m one)) (rightMap_sub_left _ _ _ _ _ _)
  have test := ipra_chain chain with flip [split A,matSub_congr ha hx,← split X]
  have h1 : Γ ⊢[PRAAx] lt zero one := le_refl one
  have sq : Γ ⊢[PRAAx] cell (gram D m one) zero zero ≐ qzero := by
    refine ipra_chain [read (rightMap_sub_right T A X one m one) h1 h1,
      matSub_at _ _ _ _ _ _ h1 h1, (recode_eq_iff_difference_zero _ _).iffMp ?_]
    exact GaussianTranslatedNonconstant.recode_congr (read test h1 h1)
  unfold same row
  ipra_enter [hi,hj] with [cA,cX,sq,h1] using [D,subst_canonicalCells,subst_cell,
    subst_gram,subst_matSub,subst_qzero]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  refine ipra_chain [← recode_eq _ (canonical_at cA hi h1), (recode_eq_iff_difference_zero _ _).iffMpr ?_,
    recode_eq _ (canonical_at cX hi h1)]
  exact ipra_chain [← matSub_at _ _ _ _ _ _ hi h1,
    ← recode_eq _ (canonical_at (matSub_canonical _ _ _ _) hi h1), gram_zero _ _ _ hi sq]

/-- Equality of the two squared norms suffices, including at zero. -/
theorem lift_of_equal_gram (hJ : Γ ⊢[PRAAx] gram J m k ≐ matId k)
    (eq : Γ ⊢[PRAAx] gram Y k one ≐ gram X m one)
    (h : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) X k m one) Y k one)
    (cX : Γ ⊢[PRAAx] canonicalCells X m one) :
    Γ ⊢[PRAAx] same (rightMap J Y m k one) X m one := by
  let A := rightMap J Y m k one
  have cY := canonical_of_same (flip h) (rightMap_canonical _ _ _ _ _)
  have back : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) A k m one) Y k one := by
    refine chain (flip (assoc _ _ _ _ _ _ _)) ?_
    change Γ ⊢[PRAAx] same (rightMap (gram J m k) Y k k one) Y k one
    ipra_rw [hJ] using [subst_same,GaussianRationalRightMapRank.subst_rightMap]
    exact rightMap_id_left _ _ _ cY
  have pair (V : PTm n) (hv : Γ ⊢[PRAAx] same (rightMap (adjoint J m k) V k m one) Y k one) :
      Γ ⊢[PRAAx] same (rightMap (adjoint A m one) V one m one) (gram Y k one) one one :=
    ipra_chain chain [post V one (reverse_product J Y m k one),
      assoc (adjoint Y k one) (adjoint J m k) V one k m one, pre (adjoint Y k one) one hv]
  refine same_of_equal_pairings (rightMap_canonical _ _ _ _ _) cX (chain (pair A back) (flip (pair X h))) ?_
  have mix := pair X h
  ipra_rw [eq] at mix using [subst_same]
  exact ipra_chain chain with flip [← absorb (adjoint X m one) A one m one,
    ← reverse_product (adjoint A m one) X one m one,star mix,
    reverse_product (adjoint X m one) X one m one,absorb (adjoint X m one) X one m one]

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

import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFrameGenerators
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReproducingKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells

/-! # Integral coordinates from a scalar action on a generated space

Suppose the weighted Gram matrix B D B* acts as a scalar a on the
column span of B. Then a times the projection of X has the explicit
coordinates D B* X. These are integral whenever B, D and X are.
No rank assumption on the columns or division by a is necessary. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Analysis.GaussianIntegerProjection

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect integerRect_adjoint integerRect_rightMap integerRect_of_same
  canonicalCells_of_integerRect)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalRowElimination (shape subst_shape)
open GaussianReproducingKernel (rowGram)
open GaussianTranslatedNonconstant (recode_eq)
open SpreadCodedMatrixAlgebra (matScale canonicalCells canonical_at subst_canonicalCells rightMap_scale_left)
open SpreadMatrixTrace (same row chain flip post pre assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint subst_adjoint)
open SpreadProjectionPairing (of_onto)
open SpreadProjectorSize (onto subst_onto)
open SpreadSplit.RegularFrame (generator)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B D X a m t k : PTm n}

def coordinates (B D X m t k : PTm n) :=
  rightMap D (rightMap (adjoint B m t) X t m k) t t k

ipra_subst coordinates

theorem fixes_adjoint (s : Γ ⊢[PRAAx] shape B m t) (c : Γ ⊢[PRAAx] canonicalCells B m t) :
    Γ ⊢[PRAAx] same (rightMap (adjoint B m t) (onto B m t) t m m) (adjoint B m t) t m := by
  have h : Γ ⊢[PRAAx] same (rightMap (onto B m t) B m m t) B m t := by
    unfold same row
    ipra_enter [hi,hj] with [s,c] using [subst_shape,subst_canonicalCells,subst_cell,
      subst_rightMap,subst_onto]
    exact (generator _ _ _ _ _ s hi hj).eqTrans (recode_eq _ (canonical_at c hi hj))
  exact chain (pre _ _ (flip (of_onto _ _ _ s).andE₁))
    (chain (flip (reverse_product _ _ _ _ _)) (star h))

theorem weighted_fixed (D : PTm n) (s : Γ ⊢[PRAAx] shape B m t)
    (c : Γ ⊢[PRAAx] canonicalCells B m t) :
    let W := rowGram B D m t
    Γ ⊢[PRAAx] same (rightMap W (onto B m t) m m m) W m m := by
  exact chain (assoc _ _ _ _ _ _ _) (pre B m
    (chain (assoc _ _ _ _ _ _ _) (pre D t (fixes_adjoint s c))))

theorem expansion (X k : PTm n) (s : Γ ⊢[PRAAx] shape B m t)
    (c : Γ ⊢[PRAAx] canonicalCells B m t)
    (h : Γ ⊢[PRAAx] same (rightMap (rowGram B D m t) (onto B m t) m m m)
      (matScale a (onto B m t) m m) m m) :
    Γ ⊢[PRAAx] same (matScale a (rightMap (onto B m t) X m m k) m k)
      (rightMap B (coordinates B D X m t k) m t k) m k := by
  refine chain (flip (rightMap_scale_left _ _ _ _ _ _)) ?_
  refine chain (post X k (chain (flip h) (weighted_fixed D s c))) ?_
  exact chain (assoc _ _ _ _ _ _ _) (pre B m (assoc _ _ _ _ _ _ _))

theorem integer_coordinates (hb : Γ ⊢[PRAAx] integerRect B m t)
    (hd : Γ ⊢[PRAAx] integerRect D t t) (hx : Γ ⊢[PRAAx] integerRect X m k) :
    Γ ⊢[PRAAx] integerRect (coordinates B D X m t k) t k :=
  integerRect_rightMap hd (integerRect_rightMap (integerRect_adjoint hb) hx)

theorem integer_projection (s : Γ ⊢[PRAAx] shape B m t) (hb : Γ ⊢[PRAAx] integerRect B m t)
    (hd : Γ ⊢[PRAAx] integerRect D t t) (hx : Γ ⊢[PRAAx] integerRect X m k)
    (h : Γ ⊢[PRAAx] same (rightMap (rowGram B D m t) (onto B m t) m m m)
      (matScale a (onto B m t) m m) m m) :
    Γ ⊢[PRAAx] integerRect (matScale a (rightMap (onto B m t) X m m k) m k) m k :=
  integerRect_of_same (expansion X k s (canonicalCells_of_integerRect hb) h)
    (integerRect_rightMap hb (integer_coordinates hb hd hx))

#print axioms subst_coordinates
#print axioms fixes_adjoint
#print axioms weighted_fixed
#print axioms expansion
#print axioms integer_coordinates
#print axioms integer_projection

end LeanProofs.IPRA.Analysis.GaussianIntegerProjection

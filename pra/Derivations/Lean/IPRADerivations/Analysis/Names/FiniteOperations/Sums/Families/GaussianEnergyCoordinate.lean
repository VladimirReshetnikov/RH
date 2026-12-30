import IPRADerivations.Analysis.Names.FiniteOperations.Sums.Families.GaussianNamedEnergy
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianPositiveSumOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianNaturalCoordinate

/-! # Lower bounding an energy from one coordinate

Read the selected coordinate at the precise multiplication clock
used in the sum. A rational lower bound on its squared modulus is
also a lower bound on the observed energy. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedEnergy

open_ipra

open GaussianExponentialRealPart (squareF squareData square_sample squarePrecision)
open GaussianFastValueCut (exponent)
open GaussianNamedFiniteSumFamily (data)
open GaussianNaturalSampleLower (real_represents)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qnormSq squared_tolerance_represents comparison_of_cleared)
open GaussianRationalNaturalScale (naturalPoint)
open RationalArgmin (rationalLE rationalLE_congr transitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (f : PR 2) (t : PTm 2) (i p N x : PTm n) :=
  ap2 f (squarePrecision f (exponent N p) (inst2 t i x)) (inst2 t i x)

ipra_subst coordinate

theorem coordinate_le (f : PR 2) (t : PTm 2) (i p N x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (coordinate f t i p N x))
      (fstT (ap2 (nameF f t) p (data N x))) := by
  let k := exponent N p
  have e := (term_at_square (Γ := Γ) f t i k x).eqTrans (square_sample f k (inst2 t i x))
  have a : Γ ⊢[PRAAx] fstT (RationalGaussianEmbedding.embed (qnormSq (coordinate f t i p N x))) ≐
      qnormSq (coordinate f t i p N x) :=
    (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
      (GaussianRationalMetric.qnormSq_canonical _))
  exact rationalLE_congr ((congrFst e).eqTrans a)
    (congrFst (GaussianNamedFiniteSumFamily.sample_at (squareF f) (squareData f t) p N x)).eqSymm
    (GaussianPositiveSumOrder.term_le_sum _ _ _ _ (terms_positive f t k N x) hi)

theorem lower_of_ratio (z A B J : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le (B*B*J) (A*A)) (hz : Γ ⊢[PRAAx] lower z A B) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (qnormSq z) :=
  transitive (comparison_of_cleared _ _ _ _ _ _ (le_refl one) (positive_product _ _ hb hb)
    (real_represents J) (squared_tolerance_represents A B hb)
    (le_congr (.eqRefl _) (by ipra_ring) hc)) hz

theorem sample_lower (f : PR 2) (t : PTm 2) (i p N x A B J : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le (B*B*J) (A*A))
    (hz : Γ ⊢[PRAAx] lower (coordinate f t i p N x) A B) :
    Γ ⊢[PRAAx] rationalLE (fstT (naturalPoint J)) (fstT (ap2 (nameF f t) p (data N x))) :=
  transitive (lower_of_ratio _ _ _ _ hb hc hz) (coordinate_le _ _ _ _ _ _ hi)

#print axioms coordinate_le
#print axioms lower_of_ratio
#print axioms sample_lower

end LeanProofs.IPRA.Analysis.GaussianNamedEnergy

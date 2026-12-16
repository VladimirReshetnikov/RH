import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingPivots

/-! # Discriminant gain for complementary rational lattices

The columns X and Y have the two complementary Gram determinants.
V is an isometric copy of Y. The pairing of X with Y − V is a
multiple of a nonsingular integer matrix. In dimension 2u this
yields the fourth powers of M^u and 2^u in the gain. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE transitive eq_le)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixTraceAndProjectors (metricGram matSub subst_metricGram subst_matSub)
open RationalMetricPairing (pairing subst_pairing columns gram_value difference_upper
  scaled_lower scaled_pairing_pivots)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSymmetricFactorization (symmetric positivePivots pivotWeight subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ A B K L z r s c r' s' c' : PTm n}
variable {H X Y V Z b M u : PTm n}

def complements (H X Y V Z b m M A K B L : PTm n) :=
  positivePivots (metricGram H Y b m) m ⋏
  matEq (metricGram H Y b m) (metricGram H V b m) m m ⋏
  integerMatrix Z m ⋏ nonzero (determinant Z m) ⋏
  matEq (scaleMat (natCode M) Z m m) (pairing H X (matSub Y V b m) b m) m m ⋏
  rationalLE (determinant (metricGram H X b m) m) (normalize (ZT.ofNat A) K) ⋏
  rationalLE (determinant (metricGram H Y b m) m) (normalize (ZT.ofNat B) L)

ipra_subst complements [subst_positivePivots,subst_metricGram,subst_matEq,subst_integerMatrix,
  subst_nonzero,subst_determinant,subst_scaleMat,subst_natCode,subst_pairing,subst_matSub,
  subst_rationalLE,subst_normalize]

theorem complementary_gain (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (sg : Γ ⊢[PRAAx] symmetric H b) (pg : Γ ⊢[PRAAx] positivePivots H b)
    (first : Γ ⊢[PRAAx] localIndex r s c I σ)
    (second : Γ ⊢[PRAAx] localIndex r' s' c' J τ)
    (left : Γ ⊢[PRAAx] splitBound D G T z I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D F T z J σ B L)
    (data : Γ ⊢[PRAAx] complements H X Y V Z b (two*u) M A K B L) :
    Γ ⊢[PRAAx] gain D G F T (pw M u*z) (pw two u) := by
  unfold complements at data
  ipra_rcases data as ⟨py,iso,int,nz,eq,hx,hy⟩
  let W := matSub Y V b (two*u)
  have pd := scaled_pairing_pivots H X W b (two*u) M Z sg pg hm nz eq
  exact pairing_gain pivotWeight (columns H X b (two*u)) (columns H W b (two*u)) b
    (two*u) (pairT H b) hb first second left right
    (transitive (eq_le (gram_value _ _ hb sg pg)) hx)
    (difference_upper Y V u B L hb sg pg py pd iso right.andE₁ hy)
    (scaled_lower X W u M Z sg pg int nz eq)

#print axioms complementary_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants

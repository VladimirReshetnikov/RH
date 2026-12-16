import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerComplement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryComplements
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerLabels

/-! # The complementary gain at the computed equalizer corank

Use blocks of width 2f. The nullity of the difference fixes the
number of complementary columns. Both column families may be
chosen for their arithmetic properties. Independence modulo the
equalizer suffices for the rank calculation on each side. The
integral quotient is computed from the difference of the original
pairings and tested with the local lifts. A matrix equality lets
those tests use the original integral columns before projection. -/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalArgmin (rationalLE)
open RationalLocalQuotient (Lifts recover)
open RationalIndependentColumns (nullity rank_from_nullity spans_of_independent)
open RationalIntegerNormalization (normalize)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalMetricPairing (independentModulo)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ A B K L r s c r' s' c' : PTm n}
variable {P H U V X Y O Q f k j M a x B₀ : PTm n}

theorem equalizer_gain (lifts : Lifts)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] localIndex r s c I σ)
    (second : Γ ⊢[PRAAx] localIndex r' s' c' J τ)
    (left : Γ ⊢[PRAAx] splitBound D G T one I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D F T one J σ B L) :
    let b := two*f*k
    let u := monus k j*f
    let m := two*u
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*j) →
    (Γ ⊢[PRAAx] independentModulo U V X O b b m) →
    (Γ ⊢[PRAAx] independentModulo U V Y Q b b m) →
    (Γ ⊢[PRAAx] matEq (pairingDifference P H U V X Y b m) B₀ m m) →
    (Γ ⊢[PRAAx] lifts.valid B₀ a m M x) →
    (Γ ⊢[PRAAx] rationalLE (determinant (metricGram H X b m) m) (normalize (ZT.ofNat A) K)) →
    (Γ ⊢[PRAAx] rationalLE (determinant (metricGram H Y b m) m) (normalize (ZT.ofNat B) L)) →
    (Γ ⊢[PRAAx] gain D G F T (pw M u) (pw two u)) := by
  intro b u m sp pp sh ph hu hv ker ix iy eq localData hx hy
  have width := Common.one_le_mul _ _ Common.one_le_two hf
  have rank := rank_from_nullity sp pp width ker
  have size : Γ ⊢[PRAAx] two*f*monus k j ≐ m := by
    unfold m u
    ipra_ring
  have span := spans_of_independent sp pp (rank.eqTrans size) ix
  have int := lifts.integer_quotient hm localData
  have div := RationalMatrixAlgebra.matEq_trans (recover M B₀ m hm)
    (RationalMatrixAlgebra.matEq_symm eq)
  have data := isometry_complements sh ph hu hv span iy int div hx hy
  have g := complementary_gain (Common.one_le_mul _ _ width hk) hm sh ph first second left right data
  ipra_rw [Common.mul_one_right] at g using [subst_gain]
  exact g

#print axioms equalizer_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants

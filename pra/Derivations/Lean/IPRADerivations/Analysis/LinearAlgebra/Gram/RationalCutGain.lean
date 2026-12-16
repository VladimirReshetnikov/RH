import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalImageRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEqualizerGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantCut

/-! # Pair gain from two ordered bases

The first blocks lie in the equalizer and have its computed dimension.
Hence the last columns give independent images under the difference.
The lift test uses these original columns before projection. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalQuotient (quotient)
open RationalIndependentColumns (nullity rank_from_nullity selectedRank
  imageLeft independent_of_image right_of_rank_nullity tail_span)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalMetricPairing (independentModulo)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D T I J τ σ : PTm n}
variable {P H U V f k j M N b m : PTm n}

def Cut.agrees (d : Cut n) (U V b : PTm n) :=
  matEq (matMul U (d.head b) b b d.width) (matMul V (d.head b) b b d.width) b d.width

theorem Cut.tail_independent (d : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ d.width)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m)
    (data : Γ ⊢[PRAAx] d.estimates H b m D I τ T M N f one)
    (eq : Γ ⊢[PRAAx] d.agrees U V b) :
    Γ ⊢[PRAAx] independentModulo U V d.last
      (imageLeft P (matSub U V b b) d.last b b m) b b m := by
  have right := right_of_rank_nullity sp pp ker rank data.andE₂.andE₂.andE₂.andE₁
  have span := tail_span U V (d.head b) d.last d.inverse b b d.width m eq right
  exact independent_of_image P _ d.last _ b b m sp pp rank span

theorem cut_gain (d e : Cut n)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le one k) (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] indexBound I σ)
    (second : Γ ⊢[PRAAx] indexBound J τ) :
    let b := two*f*k
    let u := monus k j*f
    let m := two*u
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] nullity P (matSub U V b b) b b ≐ two*f*j) →
    (Γ ⊢[PRAAx] d.estimates H b m D I τ T M N f one) →
    (Γ ⊢[PRAAx] e.estimates H b m D J σ T M N f one) →
    (Γ ⊢[PRAAx] d.agrees U V b) → (Γ ⊢[PRAAx] e.agrees U V b) →
    (Γ ⊢[PRAAx] two*f*j ≐ d.width) → (Γ ⊢[PRAAx] two*f*j ≐ e.width) →
    (Γ ⊢[PRAAx] integerMatrix (quotient M (pairingDifference P H U V d.last e.last b m) m) m) →
    (Γ ⊢[PRAAx] gain D (d.gauge M N f) (e.gauge M N f) T (pw M u) (pw two u)) := by
  intro b u m sp pp sh ph hu hv ker left right ad ae wd we localData
  have dl := d.bounds sh ph left
  have er := e.bounds sh ph right
  have rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m := by
    refine (rank_from_nullity sp pp (Common.one_le_mul _ _ Common.one_le_two hf) ker).eqTrans ?_
    unfold m u
    ipra_ring
  have ix := d.tail_independent sp pp (ker.eqTrans wd) rank left ad
  have iy := e.tail_independent sp pp (ker.eqTrans we) rank right ae
  have dx := residual_independent H U V _ _ _ b d.width m ad ix
  have ey := residual_independent H U V _ _ _ b e.width m ae iy
  have pair := residual_pairing P H U V (d.head b) (e.head b) d.last e.last b
    d.width e.width m ad ae hu hv
  exact equalizer_gain hf hk hm first second dl.andE₁ er.andE₁
    sp pp sh ph hu hv ker dx ey pair localData dl.andE₂ er.andE₂

#print axioms cut_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants

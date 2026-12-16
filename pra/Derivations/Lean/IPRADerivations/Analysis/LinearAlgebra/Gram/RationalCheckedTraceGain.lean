import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCheckedGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSplitGain

/-! # Trace-adjusted gain for two checked cuts

Both residual tails represent bases modulo the same equalizer.
Their pairing supplies the nonzero determinant needed to apply
the arithmetic lower bound to the original columns. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalIndependentColumns (selectedRank spans_of_independent imageLeft)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalLocalQuotient (quotient recover)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm)
open RationalMatrixTraceAndProjectors (matSub metricGram)
open RationalMetricPairing (independentModulo)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D D' T I J τ σ G F δ : PTm n}
variable {P H U V f u M N b m m' m'' : PTm n}

theorem Cut.checked_tail (d : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m)
    (h : Γ ⊢[PRAAx] d.checked P H U V b m' D' I τ T M N f) :
    Γ ⊢[PRAAx] independentModulo U V (d.tail H b m)
      (imageLeft P (matSub U V b b) d.last b b m) b b m := by
  have agree := h.andE₂.andE₂.andE₁
  have ix := d.tail_independent sp pp h.andE₁ rank (d.estimates_at_rank h rank) agree
  exact residual_independent H U V (d.head b) d.last _ b d.width m agree ix

theorem trace_checked_gain (d e : Cut n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (first : Γ ⊢[PRAAx] indexBound I σ)
    (second : Γ ⊢[PRAAx] indexBound J τ)
    (hδ : Γ ⊢[PRAAx] le one δ)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hu : Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ two*u)
    (left : Γ ⊢[PRAAx] d.checked P H U V b m' D' I τ T M N f)
    (right : Γ ⊢[PRAAx] e.checked P H U V b m'' D' J σ T M N f)
    (dl : let A := d.value H b (two*u)
          Γ ⊢[PRAAx] splitBound D (δ*G) T one I τ (magnitude A) (denominatorOf A) ⋏
            rationalLE A (scalarAbs A))
    (er : let B := e.value H b (two*u)
          Γ ⊢[PRAAx] splitBound D (δ*F) T one J σ (magnitude B) (denominatorOf B) ⋏
            rationalLE B (scalarAbs B)) :
    let m := two*u
    let Z := quotient M (pairingDifference P H U V d.last e.last b m) m
    (Γ ⊢[PRAAx] integerMatrix Z m) →
    ((Γ ⊢[PRAAx] nonzero (determinant Z m)) → (Γ ⊢[PRAAx] le δ (magnitude (determinant Z m)))) →
    (Γ ⊢[PRAAx] gain D G F T (pw M u*one) (pw two u)) := by
  intro m Z localData floor
  have dx := d.checked_tail sp pp rank left
  have ey := e.checked_tail sp pp rank right
  have span := spans_of_independent sp pp rank dx
  have pair := residual_pairing P H U V (d.head b) (e.head b) d.last e.last b
    d.width e.width m left.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₁ hu hv
  have div := matEq_trans (recover M _ m hm) (matEq_symm pair)
  have data := isometry_complements sh ph hu hv span ey localData div dl.andE₂ er.andE₂
  exact trace_complementary_gain hb hm sh ph first second hδ dl.andE₁ er.andE₁ data
    (floor data.andE₂.andE₂.andE₂.andE₁)

#print axioms Cut.checked_tail
#print axioms trace_checked_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants

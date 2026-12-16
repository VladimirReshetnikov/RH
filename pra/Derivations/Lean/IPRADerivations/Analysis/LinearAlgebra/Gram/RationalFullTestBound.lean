import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedFullGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairField


/-! # Two full test blocks contribute two trace discriminants

Use the exact denominator before increasing the numerator to the
maximum. The lower bound on the integral minor survives this step. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (peak)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left)
open RationalBlockTriangular (zeroMat)
open RationalExceptionalImage (certificate minor)
open RationalGramFactors (disc)
open RationalMatrixAlgebra (matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSelectedTests (values full_minor_at)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H h N c d R z : PTm n}

def Cut.middleBound (x : Cut n) (H b N f c d z Δ r : PTm n) :=
  let D := disc H (x.middle H b) b x.q
  le (pw Δ r*pw (z*d) two*denominatorOf D) (magnitude D*pw (peak N f c d) two)

theorem TracePair.full_middle (s : TracePair n) (x : Cut n) (f : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hd : Γ ⊢[PRAAx] le one d)
    (reg : Γ ⊢[PRAAx] s.regular H h)
    (sz : Γ ⊢[PRAAx] s.sizes h N c d) :
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    let A := values H E x.extra b e x.q
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (values H E x.common b e x.p) (zeroMat e x.p) e x.p) →
    (Γ ⊢[PRAAx] e ≐ x.q) →
    (Γ ⊢[PRAAx] certificate A R e x.q) →
    (Γ ⊢[PRAAx] le z (magnitude (determinant (minor A R e x.q) x.q))) →
    (Γ ⊢[PRAAx] x.middleBound H b N f c d z (s.discriminant h) two) := by
  intro b e E A hb sh ph orth full cert low
  have pos : Γ ⊢[PRAAx] le one (s.discriminant h) := reg.andE₂.andE₂.andE₁
  have scale := pw_one_le (Common.one_le_mul _ _ hd pos) two
  have mid := full_minor_at hb sh ph orth full cert low scale (s.exact_tests hh reg sz).andE₂
  exact le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) mid)
    (mul_le_mul_left _ (pw_le_pw two (maximum_left c (pw N f*d))))

#print axioms TracePair.full_middle

end LeanProofs.IPRA.Analysis.PairedDiscriminants

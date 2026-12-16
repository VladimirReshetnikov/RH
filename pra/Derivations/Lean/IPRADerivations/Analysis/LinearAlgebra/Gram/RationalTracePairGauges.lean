import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairInput

/-! # Cancel the trace factors in the two gauges of a pair

The two integral programs can have different term sizes and minors.
They share a trace discriminant, a normalized joint value and a
complementary field dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIndependentColumns (selectedRank)
open RationalLocalQuotient (quotient)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V N f c d c' d' τ σ M p i D T J O j t E F F' a K : PTm n}

theorem pair_gauges (s : TracePair n) (x y : Side n) (Y : PTm n) (z w : Side.Frame n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one M) (hn : Γ ⊢[PRAAx] le one N)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d)
    (price' : Γ ⊢[PRAAx] (s.replaceTests Y).priced y H (two*f) N c' d')
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V)
    (ij : Γ ⊢[PRAAx] integerMatrix J j)
    (sj : Γ ⊢[PRAAx] symmetric J j) (pj : Γ ⊢[PRAAx] positivePivots J j) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let u := i*f
    let m := two*u
    let X := s.tested x h
    let X' := (s.replaceTests Y).tested y h
    let Z := quotient M (pairingDifference P H U V x.cut.last y.cut.last b m) m
    let Δ := s.discriminant h
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] matEq (metricGram P U b b) H b b) →
    (Γ ⊢[PRAAx] matEq (metricGram P V b b) H b b) →
    (Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) →
    (Γ ⊢[PRAAx] z.valid X X' E F F' j t a M σ) →
    (Γ ⊢[PRAAx] w.valid X' X E F' F j t a M τ) →
    (Γ ⊢[PRAAx] X.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] X'.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] X.compatible X' H U V K b e) →
    (Γ ⊢[PRAAx] x.cut.p ≐ h*p) → (Γ ⊢[PRAAx] y.cut.p ≐ h*p) →
    (Γ ⊢[PRAAx] x.value y J j t M ≐ D*pw Δ p) →
    (Γ ⊢[PRAAx] integerMatrix Z m ⋏ (nonzero (determinant Z m) ⟶
      le (pw Δ i) (magnitude (determinant Z m)))) →
    (Γ ⊢[PRAAx] gain D (x.cut.traceGauge M N f c d) (y.cut.traceGauge M N f c' d')
      T (pw M u) (pw two u)) := by
  intro h b e u m X X' Z Δ hb sp pp sh ph iso iso' rank forward back left right eq px py power floor
  have joint := X.joint X' z w hb sp pp sh ph ij sj pj hm hn left right eq forward back
  have dim : Γ ⊢[PRAAx] m ≐ h*i := by unfold m h u; ipra_ring
  have dl := s.tested_bound x hf hn price hu hv hb sh ph sp pp left joint.andE₂.andE₁ rank px dim power
  have er := (s.replaceTests Y).tested_bound y hf hn price' hu hv hb sh ph sp pp right
    joint.andE₂.andE₂ rank py dim power
  have first : Γ ⊢[PRAAx] indexBound σ σ := .andI (le_refl _) (z.positive forward)
  have second : Γ ⊢[PRAAx] indexBound τ τ := .andI (le_refl _) (w.positive back)
  have hΔ : Γ ⊢[PRAAx] le one Δ := price.andE₁.andE₂.andE₂.andE₁
  have res := trace_checked_gain x.cut y.cut hb hm first second (pw_one_le hΔ i)
    sp pp sh ph iso iso' rank joint.andE₂.andE₁ joint.andE₂.andE₂ dl er floor.andE₁ floor.andE₂.impE
  ipra_rw [Common.mul_one_right (pw M u)] at res using [subst_gain]
  exact res

#print axioms pair_gauges

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

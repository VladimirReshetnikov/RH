import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSideMiddle
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCutBound

/-! # Complementary discriminant estimate for one side of a trace pair

The common and middle blocks absorb their own trace factors. Only the
power corresponding to the complementary field dimension remains. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (splitBound)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalExceptionalImage (certificate)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalSelectedTests (values forms)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P H U V N f c d R m τ M p i D' D I T : PTm n}

theorem side_bound (s : TracePair n) (x : Cut n)
    (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (reg : Γ ⊢[PRAAx] s.regular H (two*f))
    (sz : Γ ⊢[PRAAx] s.sizes (two*f) N c d)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V) :
    let h := two*f
    let b := s.v*h
    let e := two*h
    let E := s.tests h
    let A := values H E x.extra b e x.q
    let Δ := s.discriminant h
    let Y := x.value H b m
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] x.prepared P H U V (forms H E b e) b e m τ M f) →
    (Γ ⊢[PRAAx] certificate A R e x.q) →
    (Γ ⊢[PRAAx] integerRect R e x.q) →
    (Γ ⊢[PRAAx] matEq A R e x.q) →
    (Γ ⊢[PRAAx] x.p ≐ h*p) → (Γ ⊢[PRAAx] m ≐ h*i) →
    (Γ ⊢[PRAAx] x.estimates H b m D' I τ T M N f one) →
    (Γ ⊢[PRAAx] D' ≐ D*pw Δ p) →
    (Γ ⊢[PRAAx] le (pw x.minor two) (pw Δ s.v*pw d two)) →
    (Γ ⊢[PRAAx] splitBound D (pw Δ i*x.traceGauge M N f c d) T one I τ (magnitude Y) (denominatorOf Y) ⋏
      rationalLE Y (scalarAbs Y)) := by
  intro h b e E A Δ Y hb sh ph sp pp data cert ir vals psize rank est power cap
  have middle := s.side_middle x hf hn hd reg sz hu hv hb sh ph sp pp data cert ir vals psize rank
  have pos : Γ ⊢[PRAAx] le one Δ := reg.andE₂.andE₂.andE₁
  unfold Cut.estimates at est
  dsimp only at est
  ipra_rcases est as ⟨_,hi,scale,inv,hc,_,hz⟩
  exact x.trace_bounds sh ph hd hi scale pos middle.andE₁ inv
    (le_congr (congrMul power (.eqRefl _)) (.eqRefl _) hc) middle.andE₂ hz cap

#print axioms side_bound

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

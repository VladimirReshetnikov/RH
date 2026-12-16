import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreparedAtRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSideTraceBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCheckedTraceGain

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointGain

/-! # Reading a normalized estimate from an integral side

Keep the unscaled term and minor alongside the full lattice bound.
The latter may still contain the ambient trace discriminant. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (splitBound)
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIndependentColumns (selectedRank)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (values)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V N f c d m τ M p i D' D I T J O j t : PTm n}

def tested (s : TracePair n) (x : Side n) (h : PTm n) : Side n :=
  { x with tests := s.tests h }

def replaceTests (s : TracePair n) (Y : PTm n) : TracePair n := {s with Y := Y}

def priced (s : TracePair n) (x : Side n) (H h N c d : PTm n) :=
  let e := two*h
  let b := s.v*h
  let q := x.cut.q
  s.regular H h ⋏ s.sizes h N c d ⋏ le one d ⋏
    integerRect x.entries e q ⋏ matEq (values H (s.tests h) x.cut.extra b e q) x.entries e q ⋏
    le (pw x.cut.minor two) (pw (s.discriminant h) s.v*pw d two)

theorem tested_bound (s : TracePair n) (x : Side n)
    (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (price : Γ ⊢[PRAAx] s.priced x H (two*f) N c d)
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v (two*f) V) :
    let h := two*f
    let b := s.v*h
    let Δ := s.discriminant h
    let A := x.cut.value H b m
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] (s.tested x h).valid P H U V J O b j t (two*h) τ T M N f) →
    (Γ ⊢[PRAAx] x.cut.checked P H U V b x.tail D' I τ T M N f) →
    (Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ m) →
    (Γ ⊢[PRAAx] x.cut.p ≐ h*p) → (Γ ⊢[PRAAx] m ≐ h*i) →
    (Γ ⊢[PRAAx] D' ≐ D*pw Δ p) →
    (Γ ⊢[PRAAx] splitBound D (pw Δ i*x.cut.traceGauge M N f c d) T one I τ
      (magnitude A) (denominatorOf A) ⋏ rationalLE A (scalarAbs A)) := by
  intro h b Δ A hb sh ph sp pp valid checked rank psize dim power
  unfold priced at price
  dsimp only at price
  ipra_rcases price as ⟨reg,sz,hd,ir,vals,cap⟩
  exact s.side_bound x.cut hf hn hd reg sz hu hv hb sh ph sp pp
    (x.cut.prepared_at_rank valid.andE₁ rank) valid.andE₂.andE₁ ir vals psize dim
    (x.cut.estimates_at_rank checked rank) power cap

#print axioms tested_bound

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

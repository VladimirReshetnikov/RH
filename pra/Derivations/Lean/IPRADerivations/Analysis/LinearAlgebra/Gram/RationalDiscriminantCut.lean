import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeMaximum
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockLeftInverse
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualEqualizer

/-! # Cutting a lattice basis into three consecutive blocks

Use the first block for the common lattice. Project the next
block off the first to measure the exceptional directions and
project the last block off both to obtain the complement.
All three input bounds are read from the original basis. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalLE)
open RationalBlockLeftInverse (two_prefixes)
open RationalBlockMatrices (hcatMat)
open RationalGramFactors (disc three_blocks)
open RationalMatrixAlgebra (matMul matEq identityMat)
open RationalResidualBlock (residual)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

structure Cut (n : ℕ) where
  common : PTm n
  extra : PTm n
  last : PTm n
  p : PTm n
  q : PTm n
  inverse : PTm n
  rank : PTm n
  term : PTm n
  minor : PTm n
  index : PTm n
  weight : PTm n

namespace Cut

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H b m D I τ G T M N f z : PTm n}

def width (c : Cut n) := c.p+c.q
def head (c : Cut n) (b : PTm n) := hcatMat c.common c.extra b c.p c.q
def basis (c : Cut n) (b m : PTm n) := hcatMat (c.head b) c.last b c.width m
def middle (c : Cut n) (H b : PTm n) := residual H c.common c.extra b c.p c.q
def tail (c : Cut n) (H b m : PTm n) := residual H (c.head b) c.last b c.width m
def value (c : Cut n) (H b m : PTm n) := disc H (c.tail H b m) b m
def maximum (c : Cut n) (N f : PTm n) := peak N f c.term c.minor
def gauge (c : Cut n) (M N f : PTm n) := squared M c.rank f (c.maximum N f) c.weight

def estimates (c : Cut n) (H b m D I τ T M N f z : PTm n) :=
  let C := disc H c.common b c.p
  let U := disc H (c.middle H b) b c.q
  let Z := disc H (c.basis b m) b (c.width+m)
  le one c.minor ⋏ le one c.index ⋏ T ≐ c.index*c.weight ⋏
  matEq (matMul c.inverse (c.basis b m) (c.width+m) b (c.width+m))
    (identityMat (c.width+m)) (c.width+m) (c.width+m) ⋏
  le (D*denominatorOf C) (pw I two*magnitude C) ⋏
  le (pw (z*c.minor) two*denominatorOf U) (magnitude U*pw (c.maximum N f) two) ⋏
  le (pw (τ*c.index) two*magnitude Z)
    (pw (pw M (two*c.rank*f)*c.minor) two*denominatorOf Z)

theorem bounds (c : Cut n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (data : Γ ⊢[PRAAx] c.estimates H b m D I τ T M N f z) :
    let A := c.value H b m
    Γ ⊢[PRAAx] splitBound D (c.gauge M N f) T z I τ (magnitude A) (denominatorOf A) ⋏
      rationalLE A (scalarAbs A) := by
  unfold estimates at data
  ipra_rcases data as ⟨hd,hi,scale,inv,hc,hu,hz⟩
  have piv := two_prefixes H c.common c.extra c.last c.inverse b c.p c.q m sh ph inv
  have prod := three_blocks H c.common c.extra c.last b c.p c.q m sh piv.andE₁ piv.andE₂
  exact bounds_of_product hd hi prod hc hu hz (squared_scale M c.rank f (c.maximum N f) scale)

#print axioms bounds

end Cut
end LeanProofs.IPRA.Analysis.PairedDiscriminants

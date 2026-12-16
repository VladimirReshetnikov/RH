import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSchurMixture

/-! # Sample data for a single minor estimate

The two quadratures can have different lengths, indices and
coefficients. The projected matrix and the two slice bounds must
use the same list of isometries and the same number of terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur (sliceBounds)
open RationalIndependentColumns (isometries selectedRank)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixAverages (weighted)
open RationalMetricTraceInequalities (orthProjector)

structure MinorSamples (n : ℕ) where
  samples : SchurSum.Samples
  maps : PTm 2
  forward : PTm 2
  reverse : PTm 2
  first : PTm 2
  second : PTm 2
  majorant : PTm 2
  reverseMajorant : PTm 2
  left : PTm n
  right : PTm n
  terms : PTm n
  weights : PTm n
  action : PTm n
  height : PTm n
  width : PTm n
  source : PTm n
  target : PTm n
  den : PTm n
  bound : PTm n
  clearing : PTm n
  coeff : PTm n
  index : PTm n
  reverseIndex : PTm n
  forwardData : PTm n
  reverseData : PTm n

variable {n : ℕ}

def MinorSamples.estimates (s : MinorSamples n) (x : Cut n) (H Z m M b k f C : PTm n) :=
  let A := weighted s.samples.code s.maps s.terms s.weights s.action m
  let U := ap2 (sumF s.majorant) s.height s.forwardData
  let V := ap2 (sumF s.reverseMajorant) s.width s.reverseData
  orthProjector H s.left m ⋏ orthProjector H s.right m ⋏
  le one s.den ⋏ le one s.clearing ⋏ isometries s.maps H s.terms m s.action ⋏
  s.samples.rows s.forward s.reverse s.first s.second s.terms s.weights s.height s.width
    s.source s.target s.den s.bound s.clearing s.coeff ⋏
  matEq (matMul (matMul s.left A m m m) s.right m m m) Z m m ⋏
  x.index ≐ s.index*s.reverseIndex ⋏
  le (U*V*(s.bound*selectedRank H s.right m m)) (pw b (num 3*(k*f))*s.den) ⋏
  sliceBounds s.forward s.majorant s.terms s.height s.source s.forwardData
    M b x.rank k f x.minor C s.index ⋏
  sliceBounds s.reverse s.reverseMajorant s.terms s.width s.target s.reverseData
    M b x.rank k f x.minor C s.reverseIndex

end LeanProofs.IPRA.Analysis.PairedDiscriminants

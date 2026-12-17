import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLoss

/-! # Read the lift volume and both lattice indices from isotropic columns -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra

open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalCommonIndex (frameIndex)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalGramFactors (disc subst_disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricGraph (Coordinates columnIndex liftImage)
open RationalMetricGraph.Coordinates (model)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open TracePair (frameMinor)

structure FrameModel (n : ℕ) where
  chart : Coordinates n
  metric : PTm n
  motion : PTm n
  blocks : PTm n
  coords : PTm n

namespace FrameModel

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B J C p h d u N L : PTm n}

def image (z : FrameModel n) (p h d : PTm n) :=
  let r := z.blocks*h
  let y := z.chart.compose z.motion p h d r
  liftImage (z.chart.exchangeWith y p h d) (z.chart.system y r r d) (r+r) (p+h) d

def minor (z : FrameModel n) (p h d N : PTm n) :=
  let r := z.blocks*h
  let Y := z.chart.pulled z.motion p h d r
  frameMinor (z.chart.products Y N h r d) N z.blocks h

def index (z : FrameModel n) (B d u h : PTm n) :=
  let r := z.blocks*h
  columnIndex B z.coords d u (r+r)

/-- The pairing of the saturated columns with the constraint section
contributes its square to the allowable ambient determinant. -/
def checksAt (z : FrameModel n) (B J C p h d u N cap : PTm n) :=
  let x := z.chart
  let G := z.metric
  let r := z.blocks*h
  let a := r+r
  let Y := x.pulled z.motion p h d r
  let M := x.products Y N h r d
  d ≐ p+h+a ⋏ integerMatrix G d ⋏ nonzero (determinant G d) ⋏
    le (magnitude (determinant G d)) (cap * pw (x.pairingIndex G z.motion B p h d r u) two) ⋏
    matEq (metricGram G z.motion d d) G d d ⋏
    matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+a) d) G d d ⋏
    integerRect z.coords u a ⋏ le (rank B d u) a ⋏
    matEq (x.isotropicPair z.motion p h d r) (matMul B z.coords d u a) d a ⋏
    nonzero (determinant M (r+h)) ⋏ integerRect (matMul x.constraint Y r d (r+h)) r (r+h) ⋏
    integerRect (matMul x.negPart Y h d (r+h)) h (r+h)

def checks (z : FrameModel n) (B J C p h d u N L : PTm n) :=
  z.checksAt B J C p h d u N (pw L two)

theorem checks_of_cap {z : FrameModel n} {cap : PTm n}
    (eq : Γ ⊢[PRAAx] pw L two ≐ cap)
    (ok : Γ ⊢[PRAAx] z.checksAt B J C p h d u N cap) :
    Γ ⊢[PRAAx] z.checks B J C p h d u N L := by
  dsimp only [checksAt] at ok
  ipra_rcases ok as ⟨dim,ig,ng,bound,rest⟩
  have limit := le_congr (.eqRefl _) (congrMul eq.eqSymm (.eqRefl _)) bound
  exact .andI dim (.andI ig (.andI ng (.andI limit rest)))

theorem estimate {z : FrameModel n} (hn : Γ ⊢[PRAAx] le one N)
    (ib : Γ ⊢[PRAAx] integerRect B d u)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockDiagMat J C p h) (p+h)))
    (ok : Γ ⊢[PRAAx] z.checks B J C p h d u N L) :
    let b := p+h
    let X := z.image p h d
    let i := z.index B d u h
    let D := disc (blockDiagMat J C p h) X b b
    Γ ⊢[PRAAx] matEq (matMul (ratInv X b) X b b b) (identityMat b) b b ⋏ le one i ⋏
      le (pw (frameIndex B d u*i) two*magnitude D)
        (pw (z.minor p h d N*L) two*denominatorOf D) := by
  dsimp only [checks,checksAt] at ok
  ipra_rcases ok as ⟨dim,ig,ng,cap,iso,chart,iq,upper,cols,prod,top,bot⟩
  have den := determinant_denominator_one _ _ ig
  have limit := le_congr (.eqRefl _) ((Common.mul_one_right _).eqSymm.eqTrans
    (congrMul (.eqRefl _) den.eqSymm)) cap
  have result := z.chart.frame_estimate_with_pair (L := L) ib ig (fun _ => limit) hn dim ng iso iq upper cols nz chart prod top bot
  exact .andI result.andE₂.andE₂.andE₁ result.andE₂.andE₂.andE₂.andE₂

#print axioms checks_of_cap
#print axioms estimate

end FrameModel

end LeanProofs.IPRA.Analysis.PairedDiscriminants

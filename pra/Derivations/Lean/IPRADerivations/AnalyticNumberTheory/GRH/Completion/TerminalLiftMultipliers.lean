import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLedger

/-! Compute the multiplier rates after the finite fees have been
fixed. A signed floor gives the total volume rate. Subtracting
the two actual fees leaves the rates for the complex samples. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftMultipliers

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level)
open TerminalGainCofinalSource (data)
open TerminalGainRounding (floor floor_bounds)
open TerminalJoinNearBound (loss)
open TerminalLiftLedger (remaining)
open TerminalLiftSettled (actual)
open TerminalLocalHeight (Budget)
open TerminalOrbitComparison (Columns)
open TerminalRateDirection (amount)
open TerminalRateVolumeBalance (index)

variable {Γ : List (Fm PTm 1)}

def assign (b : Budget) (g v : ZT 1) : Budget :=
  { b with gammaArch := g, volumeArch := v, gamma := g+b.gammaFinite, volume := v+b.volumeFinite }

def quota (W A ℓ Z U : PTm 1) :=
  floor (ZT.ofNat (W*A*(ℓ+Z))-ZT.ofNat U) W

theorem volume_paid (b : Budget) (W A ℓ Z U : PTm 1)
    (h : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] zle (ZT.ofNat W*(quota W A ℓ Z U-b.volumeFinite+b.volumeFinite)+ZT.ofNat U)
      (ZT.ofNat (W*A*(ℓ+Z))) := by
  have upper := (floor_bounds (ZT.ofNat (W*A*(ℓ+Z))-ZT.ofNat U) W h).andE₁
  unfold quota
  ipra_zle zsl upper

variable (s : Inputs) (t B D M L : PTm 1) (a : Columns) (b : Budget) (A : PTm 1)

def gamma := ZT.ofNat (level s cutoffCoordinate t B)-b.gammaFinite

def volume :=
  let x := cutoffCoordinate
  let p := actual s x t B D M L
  let z := data s x t B (TerminalGainArchCofinal.level s x t D)
  let W := fact z.far*p.E*p.F
  let U := p.H*a.target*p.k*z.rank*amount s x t B D M L
  quota W a.target (level s x t B) (loss s x t B) U-b.volumeFinite

def geometry :=
  zle b.index (ZT.ofNat (index s t B a)) ⋏ le A a.target

theorem balance (u : PTm 1)
    (paid : Γ ⊢[PRAAx] (actual s cutoffCoordinate t B D M L).paid u)
    (geom : Γ ⊢[PRAAx] geometry s t B a b A) :
    Γ ⊢[PRAAx] remaining s t B D M L a
      (assign b (gamma s t B b) (volume s t B D M L a b)) A := by
  let x := cutoffCoordinate
  let p := actual s x t B D M L
  let z := data s x t B (TerminalGainArchCofinal.level s x t D)
  let W := fact z.far*p.E*p.F
  let U := p.H*a.target*p.k*z.rank*amount s x t B D M L
  have h : Γ ⊢[PRAAx] le one W :=
    le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm
      (Common.one_le_mul _ _ (factorial_positive z.far) paid.andE₂.andE₂.andE₁)
  have v := volume_paid b W a.target (level s x t B) (loss s x t B) U h
  refine .andI v (.andI geom.andE₁ (.andI geom.andE₂ ?_))
  change Γ ⊢[PRAAx] zle (gamma s t B b+b.gammaFinite) (ZT.ofNat (level s x t B))
  unfold gamma
  ipra_zle 0

#print axioms volume_paid
#print axioms balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftMultipliers

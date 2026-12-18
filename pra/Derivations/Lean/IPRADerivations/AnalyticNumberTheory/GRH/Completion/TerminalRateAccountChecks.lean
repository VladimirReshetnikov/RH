import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCorrections

/-! A covolume estimate, a natural-number inequality for the volume ratio, a filling size bound and local prime bounds suffice for the combined geometric estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderCenterName (source)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Chart)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (Arch)
open TerminalRateChainBalance (margin)
open TerminalTraceGram (Data)
open TerminalIndexCofinal (copiesAt)
open TerminalRateVolumeBalance (indexAt)
open TerminalRateExactFees (fee)
open LeanProofs.IPRA.Analysis.Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open TerminalJoinNearBound (loss)
open TerminalLongFormBudget (completionCost)
open TerminalRateDiagramLower (main)
open TerminalRateDirection (amount)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalLongFormBudget (rankFactor)
open TerminalIndexLossFee (caps)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

def checks (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (S₀ q l : PTm 1) (cost : ZT 1) (g w : Exponents) :=
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let M := c.mesh
  let L := c.horizon
  let K := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let E := levelPower (fullCount s.leftModulus x)
  let F := fact L
  let S := fact o.far
  let debit := E*(x*o.base)*totalPlaceCount x*logNum M F p
  zle (ZT.ofNat (E*F)*cost)
    (ZT.ofNat (K*r)*(ZT.ofNat (main s x t B D M L)-ZT.ofNat debit)+ZT.ofNat (E*F*(two*(r*ℓ)))) ⋏
  le (S*E*F*(K*w.growth)+K*v*o.lifts*o.rank*amount s x t B D M L)
    (S*E*F*(K*w.decay+v*loss s x t B)) ⋏
  le (bits S₀ q l+g.growth) (rankFactor o.far o.base*units o+g.decay)

theorem geometry_of_checks (s : Inputs) (t B D r v : PTm 1) (z : Chart)
    (S₀ q l : PTm 1) (cost : ZT 1) (g w : Exponents)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate))
    (hz : Γ ⊢[PRAAx] le one z.clearing)
    (localRows : Γ ⊢[PRAAx] corrections z (data s cutoffCoordinate t B (level s cutoffCoordinate t D)) v)
    (aux : z.auxiliary = monus v r)
    (h : Γ ⊢[PRAAx] checks s t B D r v z S₀ q l cost g w) :
    let K := denominator s cutoffCoordinate t B
    Γ ⊢[PRAAx] geometry s t B D r v z (quote K S₀ q l cost (g.price K) (w.price K)) := by
  intro K
  let x := cutoffCoordinate
  let p := level s x t D
  let o := data s x t B p
  let c := schedule s x t B p D r z
  let ℓ := TerminalAmountReserve.level s x t B
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  dsimp only [checks] at h
  ipra_rcases h as ⟨cov,credit,width⟩
  have finite := corrections_paid s t B D r v z left right sources large div hB bounds hz localRows
  have room := level_room s x t B p right sources.andE₁ sources.andE₂ places hB
  unfold geometry
  refine TerminalRateVolumeCancellation.of_separate cov ?_ ?_
  · exact long_of_decay (fact o.far) (levelPower (fullCount s.leftModulus x)) (fact c.horizon)
      K v o.lifts o.rank (amount s x t B D c.mesh c.horizon) ℓ (loss s x t B)
      w _ credit finite.andE₂
  · rw [aux]
    exact completion o S₀ q l r v K ℓ g _ room width finite.andE₁

#print axioms geometry_of_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

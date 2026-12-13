import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLossFee
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeBalance

/-! At the chosen level the cofinal program supplies the loss budget,
harmonic scale and vanishing tail. Thus the only index requirement
is a local bound before weighing the primes by logarithms. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexCofinal

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open EffectiveIndexPayment (indexCharge)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SpreadGreedyScalar (translates)
open SpreadRamifiedOrbit (count)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalIndexLossFee (caps)
open TerminalJoinComparison (terminalIndexCharge)
open TerminalJoinNearBound (charge)
open TerminalLocalHeight (Chart)
open TerminalOrbitComparison (Columns)
open TerminalRateClearing (denominator)
open TerminalRateExactFees (fee)
open TerminalRateLevel (normalize)
open TerminalRateSchedule (price)
open TerminalRateVolumeBalance (index indexAt)

variable {Γ : List (Fm PTm 1)}

def copiesAt (s : Inputs) (t B v d : PTm 1) :=
  translates s cutoffCoordinate t B v d*d

theorem read_at (s : Inputs) (t B v d : PTm 1) :
    Γ ⊢[PRAAx] copiesAt s t B v d*TerminalAmountReserve.level s cutoffCoordinate t B ≐
      indexAt s t B v d := by
  dsimp only [copiesAt,TerminalAmountReserve.level,indexAt,charge,terminalIndexCharge,indexCharge]
  ipra_ring

def copies (s : Inputs) (t B : PTm 1) (a : Columns) :=
  let d := count a.blocks a.interior a.factors
  translates s cutoffCoordinate t B a.target d*d

theorem read (s : Inputs) (t B : PTm 1) (a : Columns) :
    Γ ⊢[PRAAx] copies s t B a*TerminalAmountReserve.level s cutoffCoordinate t B ≐ index s t B a :=
  read_at s t B a.target (count a.blocks a.interior a.factors)

theorem paid_copies (s : Inputs) (t B D demand N T : PTm 1) (z : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] le one z.clearing)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let w := data s x t B p
    let c := price s x t B p D demand N
    (Γ ⊢[PRAAx] caps z w T) →
    (Γ ⊢[PRAAx] zle (fee z w (denominator s x t B) c.mesh c.horizon z.index)
      (ZT.ofNat (T*TerminalAmountReserve.level s x t B))) := by
  intro x p w c h
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  have orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus := by
    rw [left]
    exact dvd_self' (Common.succ_pos (num 18479))
  have win := (TerminalRateSelected.selected s x t B D sources.andE₁ sources.andE₂ large orig div
    bounds.andE₁ bounds.andE₂).andE₂.andE₂.andE₂
  have clock := TerminalGainArchSharedClock.paid s x t D (succ demand) N sources.andE₁ sources.andE₂ places
  have hM : Γ ⊢[PRAAx] le one c.mesh := le_trans (Common.one_le_succ demand) clock.andE₂.andE₂.andE₁
  have cost := TerminalRateSchedule.loss_at s x t B p D c.mesh c.horizon
    sources places hB win hM clock.andE₂.andE₁
  have far := far_cutoff_guards s x t sources.andE₁ sources.andE₂ places
  have logs := TerminalLogReserve.log_reserve B w.conductor w.far hB far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hL : Γ ⊢[PRAAx] le one w.baseLogNum := by
    exact le_trans (le_trans (by ipra_le!)
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ logs.andE₁))) logs.andE₂
  have scale := TerminalRateVolumeScale.cofinal s x t B p right sources.andE₁ sources.andE₂ places hB hL
  exact TerminalIndexLossFee.index z w (denominator s x t B) c.mesh c.horizon
    T (TerminalAmountReserve.level s x t B) hz win.andE₁ logs.andE₁ h cost scale

theorem paid_at (s : Inputs) (t B D demand N v d : PTm 1) (z : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] le one z.clearing)
    (bounds : Γ ⊢[PRAAx] le one D ⋏ le D (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := level s x t D
    let w := data s x t B p
    let c := price s x t B p D demand N
    (Γ ⊢[PRAAx] caps z w (copiesAt s t B v d)) →
    (Γ ⊢[PRAAx] zle (fee z w (denominator s x t B) c.mesh c.horizon z.index)
      (ZT.ofNat (indexAt s t B v d))) := by
  intro x p w c h
  have pay := paid_copies s t B D demand N (copiesAt s t B v d) z
    left right sources large div hB hz bounds h
  ipra_zle zsl pay with -natEq (read_at (Γ := Γ) s t B v d)

theorem paid (s : Inputs) (t B seed demand N : PTm 1) (a : Columns) (z : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] le one z.clearing) :
    let x := cutoffCoordinate
    let D := normalize s x seed
    let p := level s x t D
    let w := data s x t B p
    let c := price s x t B p D demand N
    (Γ ⊢[PRAAx] caps z w (copies s t B a)) →
    (Γ ⊢[PRAAx] zle (fee z w (denominator s x t B) c.mesh c.horizon z.index)
      (ZT.ofNat (index s t B a))) := by
  intro x D p w c
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large)
  exact paid_at s t B D demand N a.target (count a.blocks a.interior a.factors) z left right
    sources large div hB hz (TerminalRateLevel.bounds s x t seed sources.andE₁ sources.andE₂ places)

#print axioms read_at
#print axioms paid_copies
#print axioms paid_at
#print axioms read
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexCofinal

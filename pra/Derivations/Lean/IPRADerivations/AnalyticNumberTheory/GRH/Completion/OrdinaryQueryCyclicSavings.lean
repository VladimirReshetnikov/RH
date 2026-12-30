import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryReciprocalSavings
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryInverseAllowance

/-! # Retaining the entire cyclic bound at full rank

The prescribed product uses no grid denominator. Each column can
therefore use both the full source power and four per place. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderHarmonicBound (logNum)
open Products (fact)
open RationalLogarithmRate (under under_congr power product under_reciprocal_harmonic)
open SpreadColumnBasis (sourceBase sourceDegree)
open TerminalRateCyclicSourceCap (source_fit)

open LeanProofs.IPRA.IntOrder (zabs)
open RationalSupMetric (numeratorOf)
open TerminalRateCyclicSourceCap (cyclicCap)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def cyclicSaving :=
  let z := principalData q q.tailOrder one
  let a := cutoffCoordinate*z.base
  let c := w.factors.price q
  let b := sourceBase z.rank z.placeCount (z.conductor*z.twist)
  num 6*sourceDegree z.rank z.placeCount a * logNum c.mesh (fact c.horizon) b +
    z.placeCount * logNum c.mesh (fact c.horizon) (two+two)

theorem cyclic_saving
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let A := cyclicCap q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
    let F := fact (w.factors.price q).horizon
    Γ ⊢[PRAAx] under one (zabs (numeratorOf A)) F (-ZT.ofNat (w.cyclicSaving q)) := by
  intro A F
  let z := principalData q q.tailOrder one
  let c := w.factors.price q
  let a := cutoffCoordinate*z.base
  let d := num 6*sourceDegree z.rank z.placeCount a
  let b := sourceBase z.rank z.placeCount (z.conductor*z.twist)
  have hf := factorial_positive (Γ := Γ) c.horizon
  have win := w.factors.price_window q guard
  have clocks := w.principal_bounds q hN guard
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have fit := source_fit q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) one zero
    src.andE₁ src.andE₂ (le_trans (le_add_right _ _) guard.andE₂.andE₂) (le_refl _)
  have base := fit.andE₂.andE₂.andE₂.andE₂.andE₂
  have width : Γ ⊢[PRAAx] le (two+two) b := by
    have hh : Γ ⊢[PRAAx] le one (z.conductor*z.twist) := fit.andE₂.andE₂.andE₁
    have pos : Γ ⊢[PRAAx] le one (pw (z.placeCount*z.rank) two) :=
      pw_one_le (Common.one_le_mul _ _ fit.andE₂.andE₁ fit.andE₁) two
    dsimp only [b,sourceBase]
    ipra_le 2 + 6*sl hh +
      𝔞 (num 6*(z.conductor*z.twist))*sl pos
  have clock := le_trans (mul_le_mul_left c.mesh (Common.succ_le_succ base.andE₂))
    clocks.andE₂.andE₂.andE₁
  have srcRate : Γ ⊢[PRAAx] under one b F (-ZT.ofNat (logNum c.mesh F b)) :=
    under_reciprocal_harmonic base.andE₁ win.andE₁ clock
  have low := under_reciprocal_harmonic (a := two+two) (by ipra_le!) win.andE₁
    (le_trans (mul_le_mul_left c.mesh (Common.succ_le_succ width)) clock)
  have both := product hf (power d hf srcRate) (power z.placeCount hf low)
  have cap := (RationalCyclicAction.integer_cap (Γ := Γ) (cosetAllowance q) z.placeCount).andE₁
  refine under_congr hf ((congrMul (pw_base_one d) (pw_base_one z.placeCount)).eqTrans
    (one_mul _)) cap.eqSymm (.eqRefl _) ?_ both
  dsimp only [cyclicSaving,logNum,d,b,a,c,z]
  ipra_ring

#print axioms cyclic_saving

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

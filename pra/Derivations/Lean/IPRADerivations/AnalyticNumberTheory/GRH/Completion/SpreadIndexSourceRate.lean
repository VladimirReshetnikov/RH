import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalRoundedPrimeRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMeasuredAssembly
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain

/-! Price the actual source volume on a common harmonic mesh. Both
scalar multipliers carry the same exponent, so their multiplicity
cancels the two in the source divisor. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SignedFloor (zfloor)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalLogarithmRate (under under_scaled under_rounded_pair primeWeight)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainPrice (at_variable)
open TerminalIndexStack.BasisExponents (readerAmount)
open TerminalOriginalGainTranspose (classOne allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)

variable {Γ : List (Fm PTm 1)}

namespace TerminalSourceGain

def primeSum (s : SourceData) (w : PTm 2) :=
  classOne s w s.far (var 0) + s.rank*allUnits s w s.far (var 0)

private theorem rounded_at (s : SourceData) :
    s.rounded.val (var 0) (var 1 : PTm 2) =
      zfloor ⟨s.signed.pos,s.signed.neg⟩ (Syn.shift (scale s)) := by
  have eq : s.rounded.val (var 0) (var 1 : PTm 2) =
      zfloor (s.signed.val (var 0) (var 1)) (inst2 s.divisor (var 0) (var 1)) :=
    TerminalGainRounding.subst_floor ![var 0,var 1] ⟨s.signed.pos,s.signed.neg⟩ s.divisor
  rw [eq,s.divisor_at]
  have shifted (X : PTm 1) : SignedGammaWindowSelection.Grid.scalarAt X (var 1 : PTm 2) =
      Syn.shift X := TerminalWeightedWitness.read X
  simp only [ZB.val,inst2_vars,scale,TerminalOriginalPrimeLoss.denominator,
    shifted,Syn.shift,fact,subst_ap2,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]

theorem source_rate (s : SourceData) (r M L : PTm 1) (hf : Γ ⊢[PRAAx] le one s.baseLogDen)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.far) L) :
    let q := readerAmount (-s.rounded.val (var 0) (var 1)) (ZT.ofNat zero) s.far r
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) (fact s.far*(M*fact L))
      (ZT.ofNat (r*s.lifts*primeSum s (primeWeight M L))) := by
  intro q
  let w := primeWeight M L
  let g := ZT.ofNat zero - (-s.rounded.val (var 0) (var 1 : PTm 2))
  have hs := factorial_positive (Γ := Γ) s.far
  have hd : Γ ⊢[PRAAx] le one (scale s) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ Common.one_le_two hs) (Common.one_le_mul _ _ hf hf)
  have hF := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have rate := under_rounded_pair g ⟨s.signed.pos,s.signed.neg⟩ r hd hm hl (by
    dsimp only [g]
    rw [rounded_at]
    ipra_zle 0)
  have fold := TerminalOriginalGainTranspose.transpose (Γ := Γ) s w s.far (var 0)
  simp only [at_variable] at fold
  refine under_scaled (Common.one_le_mul _ _ hd hF) (Common.one_le_mul _ _ hs hF) rate ?_
  dsimp only [primeSum,scale,TerminalOriginalPrimeLoss.denominator]
  ipra_zle 0 with -(𝔞 (two*r*fact s.far*(M*fact L))*natEq fold)

#print axioms source_rate

end TerminalSourceGain

namespace SpreadRamifiedIndex.OrbitWitness

theorem source_volume_rate (w : OrbitWitness) (S : Inputs) (t D M L : PTm 1)
    (hm : Γ ⊢[PRAAx] le one M) :
    let s := data S cutoffCoordinate t w.M (level S cutoffCoordinate t D)
    let v := w.sourceVolume S t D
    (Γ ⊢[PRAAx] le (M*s.far) L) →
    (Γ ⊢[PRAAx] under (zabs (numeratorOf v)) (denominatorOf v) (fact s.far*(M*fact L))
      (ZT.ofNat (w.selectedRank S t D*s.lifts*TerminalSourceGain.primeSum s (primeWeight M L)))) := by
  intro s v hl
  exact TerminalSourceGain.source_rate s (w.selectedRank S t D) M L (factorial_positive _) hm hl

#print axioms source_volume_rate

end SpreadRamifiedIndex.OrbitWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

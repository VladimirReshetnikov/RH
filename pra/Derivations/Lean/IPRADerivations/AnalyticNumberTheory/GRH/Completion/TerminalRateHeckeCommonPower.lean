import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCommonPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeNormModels

/-! # The cleared norm models with canonical slot readings

The determinant fixing the prime range does not depend on the clearing
power. Compute that range first, multiply the positive relative degrees
and read both lists from their norm factors at that common scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalDivision (divide)
open Primes (prime)
open SignedPrimeHeight (NormList LevelModel LiftComparison Evaluation)
open SpreadRamifiedIndex (normChart)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (auxiliaryNorm volumeNorm)
open TerminalOriginalPrimeExponent (SourceData)

structure NormSlotData where
  count : PTm 1
  evaluation : Evaluation
  action : PTm 2
  exponents : PTm 2
  norms : NormList

def NormSlotData.slots (f : NormSlotData) (P : PTm 1) : HeckeSlots :=
  ⟨f.count,f.evaluation,f.action,f.exponents,f.norms.readings P⟩

def NormSlotData.check (f : NormSlotData) (q p D P : PTm 1) (G h t : PTm 2) :=
  f.evaluation.slots f.action f.exponents (f.norms.readings P) q p f.count (D*P) ⋏
    f.norms.productTest f.count G h t

structure NormInputs where
  X : LevelModel
  Y : LevelModel
  U : LiftComparison
  T : PTm 2
  T' : PTm 2
  F : NormSlotData
  H : NormSlotData

namespace NormInputs

variable {Γ : List (Fm PTm 1)} (d : NormInputs)

def power (N : PTm 1) := NormList.commonPower d.F.norms d.H.norms N

theorem power_positive (N : PTm 1) : Γ ⊢[PRAAx] le one (d.power N) :=
  NormList.commonPower_positive _ _ N

def models (N : PTm 1) : NormModels :=
  ⟨d.X,d.Y,d.U,d.T,d.T',d.F.slots (d.power N),d.H.slots (d.power N),d.F.norms,d.H.norms⟩

def testsAt (a : Data 1) (G V : PTm 2) (q p m N : PTm 1) (R : ZB) :=
  let D := a.degree
  let P := d.power N
  let read := NormList.amountBoundAt d.X d.Y m D V
  let steps := d.F.check q p D P (divide (d.X.scalar m) (d.Y.scalar m)) (Syn.shift D) one
  d.U.rawLevels d.X d.Y d.T d.T' R a.columnCount m (D*P) N read steps ⋏
    Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      d.H.check q p D P G one two)

theorem comparisonsAt (a : Data 1) (G V : PTm 2) (q p m N : PTm 1) (R : ZB)
    (h : Γ ⊢[PRAAx] d.testsAt a G V q p m N R) :
    Γ ⊢[PRAAx] (d.models N).comparisonsAt a (d.power N) q p m N G V R := by
  dsimp only [NormModels.comparisonsAt,models,NormSlotData.slots]
  refine .andI ?_ ?_
  · dsimp only [LiftComparison.rawLevels]
    ipra_enter [hi,hp]
    have z := (h.andE₁.allOpen.wk.wk.impE hi).impE hp
    ipra_rcases z as ⟨hx,hy,same,read,data,images⟩
    have cost := NormList.compare_left d.F.norms d.H.norms hi data.andE₂
    exact .andI hx (.andI hy (.andI same (.andI read (.andI (.andI data.andE₁ cost) images))))
  · unfold NormList.squaresAt
    ipra_enter [hi,hp]
    have data := (h.andE₂.allOpen.wk.wk.impE hi).impE hp
    exact .andI data.andE₁ (NormList.compare_right d.F.norms d.H.norms hi data.andE₂)

def tests (a : Data 1) (q p m N : PTm 1) (R : ZB) :=
  d.testsAt a (Syn.shift (auxiliaryNorm a)) (Syn.shift (volumeNorm a)) q p m N R

theorem comparisons (a : Data 1) (q p m N : PTm 1) (R : ZB)
    (h : Γ ⊢[PRAAx] d.tests a q p m N R) :
    Γ ⊢[PRAAx] (d.models N).comparisons a (d.power N) q p m N R := by
  exact d.comparisonsAt a (Syn.shift (auxiliaryNorm a)) (Syn.shift (volumeNorm a)) q p m N R h

theorem on_chart (a : Data 1) (o : SourceData) (τ h r q p : PTm 1) (R : ZB) :
    let N := (normChart o one τ h r a).extent o
    let P := d.power N
    let z := normChart o P τ h r a
    (Γ ⊢[PRAAx] d.tests a q p o.lifts N R) →
    (Γ ⊢[PRAAx] (d.models N).comparisons a P q p o.lifts (z.extent o) R) := by
  intro N P z
  exact d.comparisons a q p o.lifts N R

#print axioms power_positive
#print axioms comparisonsAt
#print axioms comparisons
#print axioms on_chart

end NormInputs
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

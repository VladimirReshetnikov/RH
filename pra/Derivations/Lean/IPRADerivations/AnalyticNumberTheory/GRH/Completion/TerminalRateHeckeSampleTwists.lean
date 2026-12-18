import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeTwistField
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitSample

/-! # Cyclic inputs without auxiliary field readings

The same address supplies both nonzero numerators. The remaining
nonvanishing tests refer only to the computed local denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs

open_ipra
open LeanProofs.IPRA.Analysis
open RationalDivision (divide)
open RationalMonicConstant (constant)
open SignedPrimeHeight (LiftComparison)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (Twists gammaRatio volumeRatio)
open TerminalLatticeSample (unitData withUnitEntry fixed fieldInput unit_live)

variable {Γ : List (Fm PTm 1)} (d : CyclicInputs) (a : Data 1) (z : Twists)
  (q p m N : PTm 1) (R : ZB)

def twistTests :=
  let b := LocalField.fromTwist a z
  let D := a.degree
  let ref := constant (divide (d.X.scalar m) (d.Y.scalar m)) (b.size D)
  d.U.rawLevels d.X d.Y d.T d.T' R a.columnCount m (D*b.power N) N
    (LocalField.denominators a z ⋏ (d.monic b a N).volumeTest b a m)
    (d.F.tests b D ref one q p ⋏ d.H.tests b D (b.A D) two q p)

theorem sample_tests (f : TerminalTraceGram.Data 1) (L tail r : PTm 1)
    (field : Γ ⊢[PRAAx] fieldInput (unitData f L) (withUnitEntry f L tail) r) :
    let y := fixed (unitData f L) (withUnitEntry f L tail) r
    (Γ ⊢[PRAAx] d.twistTests y z q p m N R) →
    (Γ ⊢[PRAAx] d.tests (LocalField.fromTwist y z) y (gammaRatio y z.gamma)
      (volumeRatio y z.volume) q p m N R) := by
  intro y h
  have hd : Γ ⊢[PRAAx] le one y.degree := field.andE₁
  have live := (unit_live f L tail r hd).andE₂
  have base := LocalField.sample_reads (unitData f L) (withUnitEntry f L tail) r _ _ field live live
  dsimp only [tests,LiftComparison.rawLevels]
  ipra_enter [hi,hp] with [hd]
  have t := (h.allOpen.wk.wk.impE hi).impE hp
  ipra_rcases t as ⟨hx,hy,same,read,slots,images⟩
  have rel := LocalField.reads_twist y z hd (base.allOpen.wk.wk.impE hp) read.andE₁
  exact .andI hx (.andI hy (.andI same (.andI (.andI rel read.andE₂) (.andI slots images))))

#print axioms sample_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget.CyclicInputs

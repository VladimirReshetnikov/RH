import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCyclic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistColumns

/-! # The local field readings supply nonvanishing for the twisted Gram

The two relative norms are nonzero powers of precisely the two
ratios appearing in the place comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder (nonzero_of_rationalEq)
open LeanProofs.IPRA.Analysis.RationalProductValues (nonzero_of_power)
open TerminalCorrectedGram (Data)
open TerminalIndexNorm (Twists gammaRatio volumeRatio)

theorem CyclicInputs.ratios {Γ : List (Fm PTm 1)} (d : CyclicInputs) (b : LocalField)
    (a : Data 1) (z : Twists) (q p m N : PTm 1) (R : ZB)
    (h : Γ ⊢[PRAAx] d.tests b a (gammaRatio a z.gamma) (volumeRatio a z.volume) q p m N R) :
    Γ ⊢[PRAAx] z.live a N := by
  unfold Twists.live
  ipra_enter [hi,hp]
  have obs := (h.allOpen.wk.wk.impE hi).impE hp
  have f := obs.andE₂.andE₂.andE₂.andE₁.andE₁
  have hd := f.andE₁
  have g := f.andE₂.andE₂.andE₂.andE₁
  have v := f.andE₂.andE₂.andE₂.andE₂
  exact .andI (nonzero_of_power hd (nonzero_of_rationalEq g.andE₁ g.andE₂.eqSymm))
    (nonzero_of_power hd (nonzero_of_rationalEq v.andE₁ v.andE₂.eqSymm))

#print axioms CyclicInputs.ratios

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

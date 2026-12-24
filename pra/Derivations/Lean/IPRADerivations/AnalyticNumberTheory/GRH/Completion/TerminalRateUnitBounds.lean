import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DyadicBounds
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateUnitColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! The existing diagram horizon pays the Chebyshev bound over the
whole far cutoff. The selected-place column costs at most four
base logarithms per unit of the selected weights. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUnitBounds

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchActualPrice (rowDemand)
open TerminalGainCofinalSource (cofinal_ready data)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (allUnits)
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (log_lower)
open TerminalRateSelected (far_le_base)

variable {Γ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (left : s.leftModulus = num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M*rowDemand (data s x t B P).base) L) :
    let z := data s x t B P
    let N := z.far
    let b := z.base
    let F := fact L
    let A := logNum M F b
    let U := allUnits z (column M L) N (var 0)
    Γ ⊢[PRAAx] le (num 16*F) A ⋏ le U (num 4*length z.places*b*fact N*A) := by
  intro z N b F A U
  have three : Γ ⊢[PRAAx] le (num 3) s.leftModulus := by rw [left]; ipra_le!
  have four : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 4620) (Common.pos_of_one_le (by ipra_pos)) (by ipra_ring)
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have ready := cofinal_ready s x t B P srcF srcG large hB three four six
  have cut := cofinal_cutoff_bounds s x t srcF srcG large
  have wide : Γ ⊢[PRAAx] le (pw two (num 34)) N :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (le_trans (by ipra_le!) cut.andE₁) (le_base_pw Common.one_le_two)))
      cut.andE₂.andE₂.andE₂.andE₁
  have cap : Γ ⊢[PRAAx] le N b := far_le_base s x t srcF srcG large
  have h4 : Γ ⊢[PRAAx] le (num 4) N :=
    le_trans (le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw_exp Common.one_le_two (by ipra_le!))) wide
  have hb := le_trans h4 cap
  have price := LeanProofs.IPRA.Analysis.DyadicBounds.square_power b (two*(two*N)) (fact (pw b two))
    (le_trans (by ipra_le!) hb) (le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul hb cap))
    (factorial_positive _)
  have mb := le_trans (mul_le_mul_left M price.andE₁) paid
  have mbF := le_trans mb (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L)
  have lower : Γ ⊢[PRAAx] le (num 16*F) A := log_lower M F b hM (le_trans wide cap) mbF
  have hN : Γ ⊢[PRAAx] le (logNum M F N) A :=
    HarmonicDyadic.harmonic_log_numerator_mono (M := M) (F := F) cap
  have logs : Γ ⊢[PRAAx] le (logNum M F N+num 4*F) (two*A) := by ipra_le! with [hN,lower]
  have amount := TerminalRateUnitColumn.upper z (totalPlaceCount x) M L ready hM
    (le_trans (mul_le_mul_left M cap) mb) (le_trans (mul_le_mul_left M price.andE₂) paid)
  exact .andI lower (le_trans amount (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left _ logs)))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateUnitBounds

import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterPeriods
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterCycle
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterName

/-! Pair the exact weighted periods and original unweighted character cycles
in the form used by the raw, Taylor and counted-report bounds. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterCertificates
open FourUnitCharacterName (PeriodCertificate)
open FourUnitCharacterPeriods
open FourUnitCharacterCycle

theorem five : PeriodCertificate 5 1 3 :=
  ⟨by decide, by decide, by decide, FourUnitCharacterPeriods.five, readback_five⟩

theorem eight : PeriodCertificate 8 2 5 :=
  ⟨by decide, by decide, by decide, FourUnitCharacterPeriods.eight, readback_eight⟩

theorem ten : PeriodCertificate 10 2 7 :=
  ⟨by decide, by decide, by decide, FourUnitCharacterPeriods.ten, readback_ten⟩

theorem twelve : PeriodCertificate 12 4 7 :=
  ⟨by decide, by decide, by decide, FourUnitCharacterPeriods.twelve, readback_twelve⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FourUnitCharacterCertificates

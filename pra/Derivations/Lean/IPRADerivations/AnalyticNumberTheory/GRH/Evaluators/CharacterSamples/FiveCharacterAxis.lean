import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FourUnitCharacterCertificates

/-! The original modulus-five weighted prefix has magnitude at least
one part in 128 at every paid complete-period cutoff on the real axis. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterAxis
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortPrefix)
open GaussianRationalLowerBounds (lower)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem period : FourResiduePrefix.periodLaw 5 1 3 := FourUnitCharacterPeriods.five

theorem prefix_lower (M o c K p a b tp tn den s : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count (num 5))) (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a))
    (hd : Γ ⊢[PRAAx] le one den) (axis : Γ ⊢[PRAAx] tp ≐ tn)
    (weightClock : Γ ⊢[PRAAx] le (num 128*succ M) (unit K))
    (samples : Γ ⊢[PRAAx] le (num 384*succ M+one) (unit s))
    (hc : Γ ⊢[PRAAx] le (phaseClock s) c) (cyc : Γ ⊢[PRAAx] le (cycleSamplePrecision (num 5) s) c) :
    Γ ⊢[PRAAx] lower (shortPrefix (succ M*num 5) (num 5) o c K p a b tp tn den) one (num 128) :=
  FourUnitCharacterName.prefix_lower 5 1 3 FourUnitCharacterCertificates.five M o c K p a b tp tn den s
    ho hb half hd axis weightClock samples hc cyc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterAxis

import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.ThreeRealCharacterPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterAxis

/-! The original modulus-three sampled Dirichlet prefix, specialized
from its two live residues. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterAxis

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedCharacterDyadicRadius (phaseClock)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalLowerBounds (lower)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (M o c K a b : PTm n) := TwoResidueCharacterAxis.value 3 2 M o c K a b

ipra_subst value [TwoResidueCharacterAxis.subst_value]

theorem period : TwoResidueCharacterAxis.periodLaw 3 2 :=
  fun M o c K p a b tp tn den ho hd height =>
    ThreeRealCharacterPeriod.block_step M o c K p a b tp tn den ho hd height

theorem prefix_eq (M o c K p a b tp tn den : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hd : Γ ⊢[PRAAx] le one den) (height : Γ ⊢[PRAAx] tp ≐ tn) :
    Γ ⊢[PRAAx] shortPrefix (M*num 3) (num 3) o c K p a b tp tn den ≐ value M o c K a b :=
  TwoResidueCharacterAxis.prefix_eq 3 2 period M o c K p a b tp tn den ho hd height

theorem prefix_lower (M o c K p a b tp tn den s : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hb : Γ ⊢[PRAAx] le one b) (half : Γ ⊢[PRAAx] le b (two*a)) (hd : Γ ⊢[PRAAx] le one den)
    (height : Γ ⊢[PRAAx] tp ≐ tn) (hc : Γ ⊢[PRAAx] le (phaseClock s) c)
    (budget : Γ ⊢[PRAAx] le (num 8*succ M+one) (unit s)) :
    Γ ⊢[PRAAx] lower (shortPrefix (succ M*num 3) (num 3) o c K p a b tp tn den) one (num 8) :=
  TwoResidueCharacterAxis.prefix_lower 3 2 period (Common.one_le_succ two) (le_refl two)
    M o c K p a b tp tn den s ho hb half hd height hc budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterAxis

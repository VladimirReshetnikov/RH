import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.ThreeRealCharacterAxis
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.TwoResidueCharacterName

/-! The raw and stored lower bounds for the original modulus-three
Dirichlet character, at the literal observation clocks. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (R : PTm n) := TwoResidueCharacterName.observation 3 R

theorem raw_lower (s o a b tp tn den R : PTm n)
    (source : Γ ⊢[PRAAx] RawCharacterCauchyName.source (num 3) o a b tp tn den R)
    (real : Γ ⊢[PRAAx] tp ≐ tn) (hs : Γ ⊢[PRAAx] le (observation R) s) :
    Γ ⊢[PRAAx] lower (ap2 RawCharacterGrowingWeightName.nameF s
      (RawCharacterGrowingWeightName.data (num 3) o a b tp tn den R)) one (num 16) :=
  TwoResidueCharacterName.raw_lower 3 2 ThreeRealCharacterAxis.period (Common.one_le_succ two)
    (le_refl two) s o a b tp tn den R source real hs

theorem stored_lower (o J S H i j k : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 3)))
    (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (real : Γ ⊢[PRAAx] j ≐ S*H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 8)) k) :
    Γ ⊢[PRAAx] lower (RetainedTaylorEvaluationName.scheduled (num 3) o J k (centeredVertex J S H i j))
      one (num 32) :=
  TwoResidueCharacterName.stored_lower 3 2 ThreeRealCharacterAxis.period (Common.one_le_succ two)
    (le_refl two) o J S H i j k ho hS half hr real hH hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ThreeRealCharacterName

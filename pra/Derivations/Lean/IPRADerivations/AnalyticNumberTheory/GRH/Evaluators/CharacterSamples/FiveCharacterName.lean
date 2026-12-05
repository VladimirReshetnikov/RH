import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.FiveCharacterAxis

/-! Schedule the literal four-residue modulus-five prefix and transfer its
margin to the raw Dirichlet name and the prescribed centered vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def observation (R : PTm n) := FourUnitCharacterName.observation 5 R

theorem raw_lower (s o a b tp tn den R : PTm n)
    (source : Γ ⊢[PRAAx] RawCharacterCauchyName.source (num 5) o a b tp tn den R)
    (real : Γ ⊢[PRAAx] tp ≐ tn) (hs : Γ ⊢[PRAAx] le (observation R) s) :
    Γ ⊢[PRAAx] lower (ap2 RawCharacterGrowingWeightName.nameF s
      (RawCharacterGrowingWeightName.data (num 5) o a b tp tn den R)) one (num 256) :=
  FourUnitCharacterName.raw_lower 5 1 3 FourUnitCharacterCertificates.five s o a b tp tn den R source real hs

/-- The raw observation for the analytic tail can be arbitrarily late.
The original Taylor stage only needs to pay the fixed observation s=12. -/
theorem stored_lower (o J S H i j k : PTm n) (ho : Γ ⊢[PRAAx] lt o (count (num 5)))
    (hS : Γ ⊢[PRAAx] le one S) (half : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (real : Γ ⊢[PRAAx] j ≐ S*H)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 12)) k) :
    Γ ⊢[PRAAx] lower (RetainedTaylorEvaluationName.scheduled (num 5) o J k (centeredVertex J S H i j))
      one (num 512) :=
  FourUnitCharacterName.stored_lower 5 1 3 FourUnitCharacterCertificates.five o J S H i j k ho hS half hr real hH hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiveCharacterName

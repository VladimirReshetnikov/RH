import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.RetainedPrimitivePacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCharacterAmplitudes

/-! The computed primitive inducing packet supplies the actual two
theta-amplitude rows. The phase clock is chosen for the requested
dyadic rounding tolerance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPrimitiveData

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalRiemannRefinement (termsDistance)
open RetainedCharacterDyadicRadius (phaseClock)
open GeneratedExponentTables (count rawAt)
open RawExponentTableProgram (rawDigit totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal induces selected_induces)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaCharacterAmplitudes
  (characterBody mobiusCharacterBody rawCharacterBody rawMobiusCharacterBody characterData
    character_unit_amplitudes mobius_character_unit_amplitudes
    character_terms_distance mobius_character_terms_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (Q target s : PTm n) : PTm n :=
  characterData (conductor Q target) (primitiveOrdinal Q target) (phaseClock (succ s)) s

/-- The untwisted inducing character has value `1` at `−1` precisely
when this bit is one. The quadratic twist reverses the parity. -/
def thetaParity (Q target : PTm n) : PTm n :=
  let q := conductor Q target
  eqb (rawDigit (rawAt q (primitiveOrdinal Q target)) (totientT q) (monus q one)) one

theorem theta_parity_le_one (Q target : PTm n) : Γ ⊢[PRAAx] le (thetaParity Q target) one :=
  Common.eqb_le_one _ _

theorem selected_amplitudes (Q target s N : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hi : Γ ⊢[PRAAx] lt target (count Q)) :
    let x := data Q target s
    Γ ⊢[PRAAx] unitAmplitudes characterBody N x ⋏ unitAmplitudes mobiusCharacterBody N x := by
  have selected := selected_induces Q target hQ hi
  unfold induces at selected
  ipra_rcases selected as ⟨hp, _, ho, _⟩
  have hq := Common.pos_of_one_le hp
  exact .andI (character_unit_amplitudes _ _ _ _ N hq ho (le_refl _))
    (mobius_character_unit_amplitudes _ _ _ _ N hq ho (le_refl _))

theorem selected_distances (Q target s N : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hi : Γ ⊢[PRAAx] lt target (count Q)) :
    let x := data Q target s
    Γ ⊢[PRAAx] termsDistance characterBody rawCharacterBody N x x one (unit s) ⋏
      termsDistance mobiusCharacterBody rawMobiusCharacterBody N x x one (unit s) := by
  have selected := selected_induces Q target hQ hi
  unfold induces at selected
  ipra_rcases selected as ⟨hp, _, ho, _⟩
  have hq := Common.pos_of_one_le hp
  exact .andI (character_terms_distance _ _ _ _ N hq ho (le_refl _))
    (mobius_character_terms_distance _ _ _ _ N hq ho (le_refl _))

#print axioms selected_amplitudes
#print axioms selected_distances

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPrimitiveData

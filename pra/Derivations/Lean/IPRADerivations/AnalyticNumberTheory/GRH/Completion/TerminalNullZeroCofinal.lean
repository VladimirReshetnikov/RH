import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceZero
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalPlaces

/-! # Opposite labels for the computed cofinal source

The base modulus is a positive multiple of four. The selected
list has class minus one, by the original place construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

open_ipra
open ModularArithmetic.OppositeResidueLists (minusList opposite_labels)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCofinalPlaces (fixedPlaces cutoffWithPlaces)
open TerminalGainCofinalPlaces (place_guards)
open TerminalOriginalPrimeGain (partner selected)
open TerminalOriginalPrimeGainSum (classOneMask)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_zero_guards (s : PrimeRemainderPairedSourceConfiguration.Inputs) (z t : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) z)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (h4 : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus) :
    let q := s.leftModulus
    let Q := conductor q z
    Γ ⊢[PRAAx] le (num 3) q ⋏ le one Q ⋏ dvd q Q ⋏ minusList q (fixedPlaces s z t) := by
  intro q Q
  have list := (place_guards s z t large hq h4).andE₂
  have three : Γ ⊢[PRAAx] le (num 3) q := by
    ipra_le sl (dvd_le_of_pos h4 (Common.pos_of_one_le hq)) + 1
  have pos : Γ ⊢[PRAAx] le one Q := Common.one_le_mul _ _ hq
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ two)
      (pw_one_le (Common.one_le_succ two) _)) (pw_one_le Common.one_le_two _))
  exact .andI three (.andI pos (.andI (dvd_of_multiple (.eqRefl Q)) (minus_of_members list)))

theorem cofinal_zero_exclusions (s : PrimeRemainderPairedSourceConfiguration.Inputs) (z t p τ : PTm 1)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) z)
    (hq : Γ ⊢[PRAAx] le one s.leftModulus) (h4 : Γ ⊢[PRAAx] dvd (two*two) s.leftModulus) :
    let q := s.leftModulus
    let xs := fixedPlaces s z t
    let σ := partner (conductor q z) p zero τ
    Γ ⊢[PRAAx] ((classOneMask q τ ≐ zero) ⋏ selected xs σ ≐ zero) ⋎
      ((classOneMask q σ ≐ zero) ⋏ selected xs τ ≐ zero) := by
  intro q xs σ
  ipra_rcases cofinal_zero_guards s z t large hq h4 as ⟨three,pos,div,rows⟩
  exact opposite_labels three rows (opposite_at_zero q _ p zero τ σ pos div (.eqRefl _) (.eqRefl _))

#print axioms cofinal_zero_guards
#print axioms cofinal_zero_exclusions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice

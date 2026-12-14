import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLocate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactor

/-! Read the exact multiplier of any admissible list at its filtered position. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingKronecker (labelRange subst_labelRange substitutedExponent)
open MinorSubst (degreeWord subst_degreeWord volume subst_volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (p r d U F R S V W Λ i : PTm n) :=
  factor (pw p (d+d)) d F R S V W Λ (edgeList r d U i) (powerList r d U i)
    (blocks r d U i) (letter d U i)
ipra_subst value [subst_factor,subst_edgeList,subst_powerList,subst_blocks,subst_letter]

theorem value_at (p r d U M F R S V W Λ L A B z k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] labelRange A L r) (hz : Γ ⊢[PRAAx] degreeWord d U z k)
    (h : Γ ⊢[PRAAx] couplingTotal p (chosenExponents M A L) B L + k ≐ d) :
    let t := locate p r d U M L A B z
    let i := selected p r d U M t
    Γ ⊢[PRAAx] value p r d U F R S V W Λ i ≐ factor (pw p (d+d)) d F R S V W Λ A B L z := by
  dsimp only
  have inv := (locate_spec p r d U M L A B z k hp ha hz h).andE₂
  unfold value edgeList powerList
  ipra_rw [inv.andE₁,inv.andE₂.andE₁,inv.andE₂.andE₂.andE₁,inv.andE₂.andE₂.andE₂]
    using [subst_factor,subst_digitRows]
  exact factor_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ (list_encoding _ _ _ ha).andE₂
    (list_encoding _ _ _ (power_range p d M L A B k hp h)).andE₂

theorem fields (p r d U M t : PTm n) (ht : Γ ⊢[PRAAx] lt t (size p r d U M)) :
    let i := selected p r d U M t
    let L := blocks r d U i
    let A := edgeList r d U i
    let B := powerList r d U i
    let z := letter d U i
    let k := prefDegree d U z
    Γ ⊢[PRAAx] labelRange A L r ⋏
      (couplingTotal p (chosenExponents M A L) B L + k ≐ d) ⋏ degreeWord d U z k := by
  have v := (selected_spec p r d U M t ht).andE₂.andE₁
  exact .andI (list_labels _ _ _ v.andE₁)
    (.andI v.andE₂.andE₂ (pref_word _ _ _ (letter_bound _ _ _)))

#print axioms value_at
#print axioms fields

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaEncode
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingListUnique

/-! Compute a filtered position for arbitrary lists. Every selected term returns to its own position. -/

set_option autoImplicit false
set_option maxHeartbeats 1890000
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

def edgeList (r d U i : PTm n) :=
  digitRows r (blocks r d U i) (labels r d U i)
def powerList (r d U i : PTm n) :=
  digitRows d (blocks r d U i) (powers r d U i)
ipra_subst edgeList [subst_digitRows,subst_blocks,subst_labels]
ipra_subst powerList [subst_digitRows,subst_blocks,subst_powers]

/-- Rank a term directly from arbitrary lists. Only their first L entries matter. -/
def locate (p r d U M L A B z : PTm n) :=
  address p r d U M L (substitutedExponent A r L) (substitutedExponent B d L) z
ipra_subst locate [subst_address,substitutedExponent]

theorem locate_spec (p r d U M L A B z k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] labelRange A L r) (hz : Γ ⊢[PRAAx] degreeWord d U z k)
    (h : Γ ⊢[PRAAx] couplingTotal p (chosenExponents M A L) B L + k ≐ d) :
    let t := locate p r d U M L A B z
    let i := selected p r d U M t
    Γ ⊢[PRAAx] lt t (size p r d U M) ⋏ (blocks r d U i ≐ L) ⋏
      (labels r d U i ≐ substitutedExponent A r L) ⋏
      (powers r d U i ≐ substitutedExponent B d L) ⋏ (letter d U i ≐ z) := by
  intro t i
  have e := encode p r d U M L A B z k hp ha hz h
  have a := address_spec p r d U M L _ _ z e.andE₁ e.andE₂.andE₁ e.andE₂.andE₂
  refine .andI a.andE₁ ?_
  have ei : Γ ⊢[PRAAx] i ≐ tag r d U L (substitutedExponent A r L) (substitutedExponent B d L) z :=
    a.andE₂
  ipra_rw [ei] using [subst_blocks,subst_labels,subst_powers,subst_letter]
  exact untag _ _ _ _ _ _ _ e.andE₁ e.andE₂.andE₂.andE₁ e.andE₂.andE₂.andE₂.andE₁ e.andE₂.andE₁

theorem locate_decode (p r d U M t : PTm n) (ht : Γ ⊢[PRAAx] lt t (size p r d U M)) :
    let i := selected p r d U M t
    Γ ⊢[PRAAx] locate p r d U M (blocks r d U i) (edgeList r d U i) (powerList r d U i)
      (letter d U i) ≐ t := by
  intro i
  have v := (selected_spec p r d U M t ht).andE₂.andE₁
  unfold locate edgeList powerList
  ipra_rw [list_reencode _ _ _ v.andE₁,list_reencode _ _ _ v.andE₂.andE₁] using [subst_address]
  exact address_decode p r d U M t ht

#print axioms locate_spec
#print axioms locate_decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

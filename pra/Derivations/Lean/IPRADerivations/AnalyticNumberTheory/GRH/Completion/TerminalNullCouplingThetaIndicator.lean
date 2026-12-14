import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLocate
import IPRADerivations.Foundations.FiniteGluing

/-! Read the zero or one multiplier on the original search box. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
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
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every admissible ordered input has a tag in the original box,
with multiplier exactly one. No cutoff on B is needed as an input. -/
theorem indicator_on (p r d U M L A B z k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] labelRange A L r) (hz : Γ ⊢[PRAAx] degreeWord d U z k)
    (h : Γ ⊢[PRAAx] couplingTotal p (chosenExponents M A L) B L + k ≐ d) :
    let i := tag r d U L (substitutedExponent A r L) (substitutedExponent B d L) z
    Γ ⊢[PRAAx] lt i (horizon r d U) ⋏ (sg (keep p r d U M i) ≐ one) := by
  have e := encode p r d U M L A B z k hp ha hz h
  have hL := e.andE₁
  have word := e.andE₂.andE₁
  have v := e.andE₂.andE₂
  have inv := untag r d U L _ _ z hL v.andE₁ v.andE₂.andE₁ word
  refine .andI (tag_bound r d U L _ _ z hL v.andE₁ v.andE₂.andE₁ word) (sg_of_ne ?_)
  unfold keep
  ipra_rw [inv.andE₁,inv.andE₂.andE₁,inv.andE₂.andE₂.andE₁,inv.andE₂.andE₂.andE₂]
    using [subst_test]
  exact test_of_valid _ _ _ _ _ _ _ _ _ v

theorem indicator_off (p r d U M i : PTm n)
    (h : Γ ⊢[PRAAx] neg (valid p r d U M (blocks r d U i) (labels r d U i)
      (powers r d U i) (letter d U i))) :
    Γ ⊢[PRAAx] sg (keep p r d U M i) ≐ zero := by
  ipra_cases (eq_or_ne (keep p r d U M i) zero) as [off,live] with [h]
  · ipra_rw [off,sg_zero]
  · exact .botE _ (h.impE (valid_of_test _ _ _ _ _ _ _ _ _ live))

#print axioms indicator_on
#print axioms indicator_off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFilter

/-! Every valid tag has a unique position in the filtered list. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec rank_lt_size sel_rank)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel selected_increasing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def address (p r d U M L E J z : PTm n) :=
  position p r d U M (tag r d U L E J z)
ipra_subst address [subst_position,subst_tag]

theorem address_spec (p r d U M L E J z : PTm n) (hL : Γ ⊢[PRAAx] le L d)
    (hz : Γ ⊢[PRAAx] lt z (span d U)) (v : Γ ⊢[PRAAx] valid p r d U M L E J z) :
    let t := address p r d U M L E J z
    Γ ⊢[PRAAx] lt t (size p r d U M) ⋏ (selected p r d U M t ≐ tag r d U L E J z) := by
  intro t
  have bound := tag_bound r d U L E J z hL v.andE₁ v.andE₂.andE₁ hz
  have inv := untag r d U L E J z hL v.andE₁ v.andE₂.andE₁ hz
  have kept : Γ ⊢[PRAAx] neg (inst2 keepBody (tag r d U L E J z) (inputs p r d U M) ≐ zero) := by
    have e := body_at (Γ := Γ) p r d U M (tag r d U L E J z)
    unfold keep at e
    ipra_rw [inv.andE₁,inv.andE₂.andE₁,inv.andE₂.andE₂.andE₁,inv.andE₂.andE₂.andE₂] at e
      using [subst_test]
    exact .impI ((test_of_valid _ _ _ _ _ _ _ _ _ v).wk.impE (e.wk.eqSymm.eqTrans .hyp0))
  exact .andI (rank_lt_size keepBody bound kept) (sel_rank keepBody bound kept)

theorem address_decode (p r d U M t : PTm n) (ht : Γ ⊢[PRAAx] lt t (size p r d U M)) :
    let i := selected p r d U M t
    Γ ⊢[PRAAx] address p r d U M (blocks r d U i) (labels r d U i) (powers r d U i)
      (letter d U i) ≐ t := by
  intro i
  unfold address
  ipra_rw [tag_decode] using [subst_position]
  exact (selected_spec p r d U M t ht).andE₂.andE₂

#print axioms address_spec
#print axioms address_decode

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

import IPRADerivations.Combinatorics.WeightedTests.SpreadFirstBlockList
import IPRADerivations.Combinatorics.WeightedTests.SpreadPortionInclusion

/-! # A common upper bound on both masks, independent of the assignment -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Listing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerAbsorption (remainder)
open ResiduePivot (matrixMask)
open Slots (atPlace window state space rows productRows readField readCount zeroList
  subst_atPlace subst_window subst_state subst_space subst_zeroList open_le_unlisted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B L : PTm 2} {q d j z ρ R N x : PTm n}

def unlisted (L : PTm 2) : PTm 2 := monus one (hit L (var 0) (var 1))

theorem unlisted_at (L : PTm 2) (s x : PTm n) :
    inst2 (unlisted L) s x = monus one (hit L s x) := by
  change Syn.subst ![s,x] (unlisted L) = _
  simp [unlisted,subst_hit]

theorem terminal_included (V L : PTm 2) (N v j M z q ρ t : PTm n) :
    Γ ⊢[PRAAx] included (Slots.fixer V) (remainder (marked L)) (unlisted L) N v
      (atPlace j M z (window q ρ t)) t := by
  apply included_fixer
  unfold dominates
  ipra_enter [_hs] using [subst_inst2,subst_atPlace,subst_window]
  rw [show ∀ (s x : PTm (n+1)), inst2 (remainder (marked L)) s x = monus one (inst2 (marked L) s x) by
    simp [inst2,remainder],unlisted_at]
  ipra_rw [marked_at] using [subst_hit]
  exact le_refl _

theorem open_included (V : PTm 2) (v M : PTm n)
    (hp : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] le one d)
    (hρ : Γ ⊢[PRAAx] le one ρ) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] zeroList A B L q d j z R N x) :
    Γ ⊢[PRAAx] included (Slots.fixer V)
      (remainder (matrixMask (rows (productRows A B)) readField readCount)) (unlisted L) N v
      (atPlace j M (state q d M (space q d z)) (window q ρ (data R N x))) (data R N x) := by
  apply included_fixer
  unfold dominates
  ipra_enter [_hs] with [hp,hd,hρ,hR,h] using [subst_inst2,subst_atPlace,subst_window,
    subst_state,subst_space,subst_data,subst_zeroList]
  rw [unlisted_at]
  exact open_le_unlisted _ _ hp hd hρ hR h

#print axioms terminal_included
#print axioms open_included

end LeanProofs.IPRA.Combinatorics.WeightedTests.Listing

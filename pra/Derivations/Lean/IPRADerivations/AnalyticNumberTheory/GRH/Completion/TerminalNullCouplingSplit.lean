import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRadix

/-! Separate the digits of an appended block, then the last digit of a power.
The left factor of a sparse product uses the low digits in each split. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem block_index_split (W t offset k : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] rem t (pw W (offset+k)) ≐
      pw W offset * rem (quo t (pw W offset)) (pw W k) + rem t (pw W offset) ⋏
      lt (rem t (pw W offset)) (pw W offset) ⋏
      lt (rem (quo t (pw W offset)) (pw W k)) (pw W k) := by
  have lo := Common.pos_of_one_le (pw_one_le hW offset)
  have hi := Common.pos_of_one_le (pw_one_le hW k)
  refine .andI ?_ (.andI (div_mod_at lo).andE₂ (div_mod_at hi).andE₂)
  ipra_rw [pw_add] using [rem]
  exact (Division.div_mod_mul lo hi).andE₂

theorem power_index_split (W t offset v : PTm n) (hW : Γ ⊢[PRAAx] le one W) :
    Γ ⊢[PRAAx] rem (quo t (pw W offset)) (pw W (succ v)) ≐
      pw W v * digit W t (offset+v) + rem (quo t (pw W offset)) (pw W v) ⋏
      lt (rem (quo t (pw W offset)) (pw W v)) (pw W v) ⋏ lt (digit W t (offset+v)) W := by
  have base := Common.pos_of_one_le hW
  have lo := Common.pos_of_one_le (pw_one_le hW offset)
  have hi := Common.pos_of_one_le (pw_one_le hW v)
  refine .andI ?_ (.andI (div_mod_at hi).andE₂ (div_mod_at base).andE₂)
  have step := (Division.div_mod_mul (x := t) lo hi).andE₁
  unfold digit
  ipra_rw [pw_succ,pw_add,step] using [rem,quo]
  exact (Division.div_mod_mul hi base).andE₂

#print axioms block_index_split
#print axioms power_index_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

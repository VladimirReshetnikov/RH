import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceOffsets
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ProductBounds
import IPRADerivations.Foundations.PowerTactics

/-! # Paying for all column and box offsets from the far cutoff

The sixth power suffices for the two repeated costs. This separates
the offset estimates from the higher power needed by the stage price. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

open_ipra
open LeanProofs.IPRA.Analysis.ProductBounds (repeated_pair_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m h j g N L x b : PTm n}

theorem offset_costs (rank : Γ ⊢[PRAAx] le (level m h j) N)
    (hj : Γ ⊢[PRAAx] le j N) (hg : Γ ⊢[PRAAx] le g N)
    (hN : Γ ⊢[PRAAx] le (num 3) N)
    (size : Γ ⊢[PRAAx] le (pw N (num 6)) b)
    (hx : Γ ⊢[PRAAx] le two x) (half : Γ ⊢[PRAAx] le (two*L) x)
    (hL : Γ ⊢[PRAAx] le L N) :
    let B := columnOffset m h j g
    let J := boxOffset m h j g
    Γ ⊢[PRAAx] le (L*(b+B)) (x*b) ⋏ le (N*L*(B+J)) (x*b) ⋏
      le (N*N*N) b ⋏ le J (x*b) := by
  intro B J
  have pos : Γ ⊢[PRAAx] le one N := le_trans (by ipra_le!) hN
  have lift : Γ ⊢[PRAAx] le (N*N*N) (N*N*N*N) := by ipra_le 𝔞 (N*N*N)*sl pos
  have small : Γ ⊢[PRAAx] le (N*N*N*N) b :=
    le_trans (by ipra_pow_le with [pos]) size
  have total : Γ ⊢[PRAAx] le (N*L*(N*N*N*N)) b :=
    le_trans (mul_le_mul_right _ (mul_le_mul_left N hL))
      (le_congr (by ipra_pow_eq) (.eqRefl _) size)
  ipra_rcases stage_offsets rank hj hg hN as ⟨left,right⟩
  have both := repeated_pair_le hx half (le_trans left lift) right small total
  refine .andI both.andE₁ (.andI both.andE₂ (.andI (le_trans lift small) ?_))
  refine le_trans (le_trans right small) ?_
  ipra_le 𝔞 b*sl (le_trans Common.one_le_two hx)

#print axioms offset_costs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

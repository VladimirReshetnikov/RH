import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoiceStageSizes
import IPRADerivations.Core.Conjunction
import IPRADerivations.Foundations.LeastExponent

/-! # Sizes of the two lift frames

At stage j the ranks of X and Y are k+j(5r+1) and r+j·5r.
Each fits the final rank of X. Even two copies of that final rank fit x⁷. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

open_ipra
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open SpreadBesselScale (sourceRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftRank (x j : PTm n) := sourceRank x+j*rankIncrement x
def rowRank (x j : PTm n) := auxiliaryRank x+j*(num 5*auxiliaryRank x)

private theorem subst_near {l : ℕ} (σ : Fin n → PTm l) (x : PTm n) :
    Syn.subst σ (nearRank x) = nearRank (Syn.subst σ x) := by
  change Syn.subst σ (pw two (Foundations.LeastExponent.leastExponent (num 4) x)) =
    pw two (Foundations.LeastExponent.leastExponent (num 4) (Syn.subst σ x))
  simp [pw, Foundations.LeastExponent.subst_leastExponent]

ipra_subst liftRank [sourceRank,rankIncrement,subst_near,auxiliaryRank,BertrandRank.subst_primeRank]
ipra_subst rowRank [auxiliaryRank,BertrandRank.subst_primeRank]

theorem lift_rank_bound (x : PTm n) (hx : Γ ⊢[PRAAx] le (num 40) x) :
    Γ ⊢[PRAAx] le (two*liftRank x (nearRank x)) (pw x (num 7)) := by
  have pos : Γ ⊢[PRAAx] le one x := le_trans (by ipra_le!) hx
  have hm := (SpreadBesselScale.ranks x (le_trans (by ipra_le!) hx)).andE₁
  have hr := (admissible_rank_bounds x pos).andE₂.andE₂.andE₂.andE₁
  have p := pw_one_le pos (num 5)
  have hk : Γ ⊢[PRAAx] le (sourceRank x) (num 4*pw x (num 5)) := by
    refine le_trans (Common.monus_le_self _ _) ?_
    ipra_le sl hr + sl p
  have hh : Γ ⊢[PRAAx] le (rankIncrement x) (num 16*pw x (num 5)) := by
    unfold rankIncrement
    ipra_le 5*sl hr + sl p
  have top : Γ ⊢[PRAAx] le (two*liftRank x (nearRank x)) (num 40*x*pw x (num 5)) := by
    unfold liftRank
    ipra_le 2*sl hk + 2*sl (Common.mul_le_mul hm hh) + 𝔞 (num 8*pw x (num 5))*sl pos
  exact le_trans top (le_congr (.eqRefl _) (by ipra_pow_eq)
    (mul_le_mul_right (pw x (num 5)) (mul_le_mul_right x hx)))

theorem frame_rank_caps (x j : PTm n) (hj : Γ ⊢[PRAAx] le j (nearRank x)) :
    Γ ⊢[PRAAx] le (liftRank x j) (liftRank x (nearRank x)) ⋏
      le (rowRank x j) (liftRank x (nearRank x)) := by
  refine .andI (Common.add_le_add (le_refl _) (mul_le_mul_right (rankIncrement x) hj)) ?_
  unfold liftRank rowRank sourceRank rankIncrement
  ipra_le 𝔞 (num 5*auxiliaryRank x)*sl hj +
    sl (Common.le_add_monus (succ (auxiliaryRank x)) (nearRank x)) + 1

theorem frame_ranks (x j : PTm n) (hx : Γ ⊢[PRAAx] le (num 40) x)
    (hj : Γ ⊢[PRAAx] le j (nearRank x)) :
    Γ ⊢[PRAAx] le (liftRank x j) (pw x (num 7)) ⋏ le (rowRank x j) (pw x (num 7)) ⋏
      le (liftRank x j+rowRank x j) (pw x (num 7)) := by
  ipra_rcases frame_rank_caps x j hj as ⟨a,b⟩
  have sum := le_trans (le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add a b))
    (lift_rank_bound x hx)
  exact ipra_and [le_trans (le_add_right _ _) sum,le_trans (le_add_left _ _) sum,sum]

theorem level_rank_bound (x j : PTm n) (hx : Γ ⊢[PRAAx] le (num 40) x)
    (hj : Γ ⊢[PRAAx] lt j (nearRank x)) :
    Γ ⊢[PRAAx] le (level (sourceRank x) (rankIncrement x) j) (pw x (num 7)) :=
  (frame_ranks x (succ j) hx hj).andE₁

#print axioms subst_liftRank
#print axioms subst_rowRank
#print axioms lift_rank_bound
#print axioms frame_rank_caps
#print axioms frame_ranks
#print axioms level_rank_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullChoice.Stage

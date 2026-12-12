import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkChosenPrime

/-! The rank interval and the actual half gap r^8 fit the weight
reserve at the far cutoff. We use x^53 ≤ N and N² ≤ b here. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselScale

open_ipra
open SpreadBesselColumns (extra)
open SpreadLinkRatio (wide)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank admissible_rank_bounds)
open PrimeRemainderPlaceWeights (offWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceRank (x : PTm n) := monus (succ (auxiliaryRank x)) (nearRank x)

def halfGap (x : PTm n) := pw (auxiliaryRank x) (num 8)

private theorem rank_budget (x m r : PTm n) (hx : Γ ⊢[PRAAx] le (num 32) x)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x)) (hr : Γ ⊢[PRAAx] le (pw x (num 5)) r) :
    Γ ⊢[PRAAx] le m x ⋏ wide (monus (succ r) m) m := by
  have h4 : Γ ⊢[PRAAx] le (num 4) x := by ipra_le! with [hx]
  have hm' := Common.le_of_sq_le (le_trans hm (mul_le_mul_right x h4))
  have mx := Common.mul_le_mul hm' hm'
  have tx : Γ ⊢[PRAAx] le (num 257) (x*x) :=
    le_trans (by ipra_le!) (Common.mul_le_mul hx hx)
  have small : Γ ⊢[PRAAx] le (num 257*x*x) r :=
    le_trans (mul_le_mul_right x (mul_le_mul_right x tx)) (le_trans (by ipra_pow_le with [hx]) hr)
  have x2 : Γ ⊢[PRAAx] le x (x*x) := by ipra_pow_le with [hx]
  refine .andI hm' ?_
  unfold wide
  ipra_le 256*sl mx+sl hm'+sl x2+sl small+sl (Common.le_add_monus (succ r) m)+1

private theorem shift_budget (x m r k : PTm n)
    (hx : Γ ⊢[PRAAx] le (num 32) x) (hm : Γ ⊢[PRAAx] le m x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) (hk : Γ ⊢[PRAAx] le k r) :
    Γ ⊢[PRAAx] le (two*m*extra k m (pw r (num 8))) (pw x (num 53)) := by
  have r6 : Γ ⊢[PRAAx] le r (pw x (num 6)) :=
    le_trans hr (by ipra_pow_le with [hx])
  have m2 : Γ ⊢[PRAAx] le (two*m) (pw x two) :=
    le_trans (mul_le_mul_left two hm) (by ipra_pow_le with [hx])
  have s := Common.mul_le_mul m2 (pw_le_pw (num 8) r6)
  have a : Γ ⊢[PRAAx] le (two*m*pw r (num 8)) (pw x (num 50)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) s
  have b : Γ ⊢[PRAAx] le k (pw x (num 50)) :=
    le_trans (le_trans hk r6) (by ipra_pow_le with [hx])
  have cap : Γ ⊢[PRAAx] le (extra k m (pw r (num 8))) (two*pw x (num 50)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add b a)
  exact le_trans (Common.mul_le_mul m2 cap) (by ipra_pow_le with [hx])

theorem ranks (x : PTm n) (hx : Γ ⊢[PRAAx] le (num 32) x) :
    let k := sourceRank x
    let m := nearRank x
    Γ ⊢[PRAAx] le m x ⋏ le one k ⋏ wide k m ⋏
      le (two*m*extra k m (halfGap x)) (pw x (num 53)) := by
  intro k m
  let r := auxiliaryRank x
  ipra_rcases admissible_rank_bounds x (by ipra_le! with [hx]) as ⟨_,sq,lo,hi,_⟩
  ipra_rcases rank_budget x m r hx sq lo as ⟨hm,hw⟩
  have pos : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have hk : Γ ⊢[PRAAx] le one k :=
    le_trans (by ipra_pos with [pos] : Γ ⊢[PRAAx] le one (num 256*m*m)) hw
  have mr : Γ ⊢[PRAAx] le m (succ r) :=
    le_trans hm (le_trans (le_base_pw (Common.one_le_succ (num 4))) (le_trans lo (le_succ_self r)))
  have kr : Γ ⊢[PRAAx] le k r := by
    have e : Γ ⊢[PRAAx] succ r ≐ m+k := eq_add_of_le mr
    ipra_le! with [pos,e]
  exact .andI hm (.andI hk (.andI hw (shift_budget x m r k hx hm hi kr)))

theorem weight (x N b : PTm n) (hx : Γ ⊢[PRAAx] le one x)
    (hN : Γ ⊢[PRAAx] le (pw x (num 53)) N)
    (hb : Γ ⊢[PRAAx] le (N*N) b) :
    Γ ⊢[PRAAx] le (pw x (num 53)) (offWeight x N b) := by
  have npos := le_trans (pw_one_le hx _) hN
  have top := le_trans hb (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right b hx))
  exact le_trans hN (Division.le_quo_of_mul_le (Common.pos_of_one_le npos) top)

#print axioms ranks
#print axioms weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselScale

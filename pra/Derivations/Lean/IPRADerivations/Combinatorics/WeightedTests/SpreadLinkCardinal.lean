import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkLabels
import IPRADerivations.Combinatorics.WeightedTests.SpreadFixerScore

/-! Price the labels of the scalar cosets. The label consists of
one residue at each chosen place and one reduced group element.
The same argument works at any fixer with at most f places. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkLabels

open_ipra
open SpreadMinorBudget (scale)
open SpreadFixerScore (multiplier)
open SpreadResidueCount (total)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reserve (b k f r M : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hk : Γ ⊢[PRAAx] le (num 5) k)
    (hf : Γ ⊢[PRAAx] le one f) (hr : Γ ⊢[PRAAx] le r f)
    (hm : Γ ⊢[PRAAx] le M (pw b (num 23))) :
    Γ ⊢[PRAAx] le (pw (scale b k) r*pw M f*num 4) (pw b (num 11*(k*f))) := by
  have digits : Γ ⊢[PRAAx] le (succ (num 6*k*r+num 23*f)) (num 11*(k*f)) := by
    ipra_le 6*𝔞 k*sl hr + 5*𝔞 f*sl hk + 2*sl hf+1
  have e := pw_le_pw_exp (by ipra_le! with [hb] : Γ ⊢[PRAAx] le one b) digits
  refine le_trans (Common.mul_le_mul (mul_le_mul_left _ (pw_le_pw f hm))
    (by ipra_le! with [hb] : Γ ⊢[PRAAx] le (num 4) b)) ?_
  refine le_congr ?_ (.eqRefl _) e
  exact (pw_succ _ _).eqTrans (congrMul ((pw_add _ _ _).eqTrans
    (congrMul (pw_pow _ _ _).eqSymm (pw_pow _ _ _).eqSymm)) (.eqRefl _))

def space (b k f G d L B : PTm n) := le (pw b (num 11*(k*f))*(B*L)) (G*d)

ipra_subst space

theorem capacity (rank : PTm 2) (G d L b k f M B i z : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hk : Γ ⊢[PRAAx] le (num 5) k)
    (hf : Γ ⊢[PRAAx] le one f) (hr : Γ ⊢[PRAAx] le (inst2 rank i z) f)
    (hm : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (room : Γ ⊢[PRAAx] space b k f G d L B) :
    Γ ⊢[PRAAx] le (num 4*multiplier rank b k z i L*(pw M f*B)) (G*d) := by
  have h := reserve b k f _ M hb hk hf hr hm
  refine le_trans ?_ room
  unfold multiplier
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right (B*L) h)

theorem price (save load fixer scalar rank : PTm 2) (G d L b k f M B i z u x : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hk : Γ ⊢[PRAAx] le (num 5) k)
    (hf : Γ ⊢[PRAAx] le one f) (hr : Γ ⊢[PRAAx] le (inst2 rank i z) f)
    (hm : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (room : Γ ⊢[PRAAx] space b k f G d L B)
    (lab : Γ ⊢[PRAAx] labels save load fixer scalar (pw M f*B) G (pairT i z) u x) :
    Γ ⊢[PRAAx] le (num 4*multiplier rank b k z i L*total fixer scalar G (pairT i z) u) (G*d) := by
  exact le_trans (mul_le_mul_left _ (count _ _ _ _ _ _ _ _ _ lab))
    (capacity rank G d L b k f M B i z hb hk hf hr hm room)

theorem identity_cost {P M f B G d : PTm n}
    (hm : Γ ⊢[PRAAx] le one M)
    (cap : Γ ⊢[PRAAx] le (num 4*P*(pw M f*B)) (G*d)) :
    Γ ⊢[PRAAx] le (P*(B*d)) (G*(d*d)) := by
  have h := pw_one_le hm f
  ipra_le 𝔞 d*sl cap + 4*𝔞 P*𝔞 B*𝔞 d*sl h + 3*𝔞 P*𝔞 B*𝔞 d

#print axioms capacity
#print axioms price
#print axioms identity_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkLabels

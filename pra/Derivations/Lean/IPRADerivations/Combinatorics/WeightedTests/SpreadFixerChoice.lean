import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueCount
import IPRADerivations.Probability.UnionUtility
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorBudget

/-! Select a fixer maximizing its weighted mass times the
stabilizer factor to the number of assigned places. Any refinement
using another place has mass at most the integer allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerChoice

open_ipra
open LeanProofs.IPRA.Probability.UnionUtility (Ag argmax)
open SpreadResidueCount (total)
open SpreadMinorBudget (scale allowance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (G S y z : PTm n) := pairT (pairT G S) (pairT y z)

def mass (w f : PTm 2) (G y z i : PTm n) := total w f G y (pairT i z)

def cost (w f rank : PTm 2) (G S y z i : PTm n) :=
  pw S (inst2 rank i z) * mass w f G y z i

def value (w f rank : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  cost w f rank (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def choice (w f rank : PTm 2) (I G S y z : PTm n) :=
  Ag (value w f rank) (succ I) (params G S y z)

ipra_subst params
ipra_subst mass
ipra_subst cost
ipra_subst choice [Ag]

theorem value_at (w f rank : PTm 2) (G S y z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (value w f rank) i (params G S y z) ≐ cost w f rank G S y z i := by
  ipra_eval [value,params,subst_cost]

theorem prefer (w f rank : PTm 2) (I G S y z j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ I)) :
    let i := choice w f rank I G S y z
    Γ ⊢[PRAAx] lt i (succ I) ⋏ le (cost w f rank G S y z j) (cost w f rank G S y z i) := by
  have e := argmax (value w f rank) (x := params G S y z) hj
  exact .andI e.andE₁ (le_congr (value_at _ _ _ _ _ _ _ _) (value_at _ _ _ _ _ _ _ _) e.andE₂)

theorem baseline (w f rank : PTm 2) (I G S y z : PTm n)
    (hS : Γ ⊢[PRAAx] le one S)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift G) ⟶
      inst2 f (var 0) (pairT zero (Syn.shift z)) ≐ one)) :
    let i := choice w f rank I G S y z
    Γ ⊢[PRAAx] le (ap2 (sumF w) G y) (cost w f rank G S y z i) := by
  have v : Γ ⊢[PRAAx] ap2 (sumF w) G y ≐ mass w f G y z zero := by
    unfold mass total
    apply sum_congr_bounded
    ipra_enter [hs]
    ipra_rw [SpreadResidueCount.restrict_at w f _ _ _,h.allOpen.wk.impE hs,one_mul _]
  refine le_trans ?_ (prefer w f rank I G S y z zero (zero_lt_succ _)).andE₂
  exact le_congr ((one_mul _).eqTrans v.eqSymm) (.eqRefl _)
    (mul_le_mul_right _ (pw_one_le hS _))

theorem extension (w f rank : PTm 2) (I G b k y z j H : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hj : Γ ⊢[PRAAx] lt j (succ I)) :
    let i := choice w f rank I G (scale b k) y z
    Γ ⊢[PRAAx] lt (inst2 rank i z) (inst2 rank j z) ⟶
      le H (mass w f G y z j) ⟶ le H (allowance b k (mass w f G y z i)) := by
  intro i
  let S := scale b k
  have hS : Γ ⊢[PRAAx] le one S := pw_one_le hb _
  have e := (prefer w f rank I G S y z _ hj).andE₂
  refine .impI (.impI ?_)
  let P := lt (inst2 rank i z) (inst2 rank j z)
  let Q := le H (mass w f G y z j)
  have len : Q :: P :: Γ ⊢[PRAAx] P := Prf.hyp0.wk
  have bound : Q :: P :: Γ ⊢[PRAAx] Q := .hyp0
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le hS.wk.wk)
  apply Common.mul_cancel_le (pw_one_le hS.wk.wk (inst2 rank i z))
  have t := Common.mul_le_mul (pw_le_pw_exp hS.wk.wk len) bound
  refine le_trans (le_congr ?_ (.eqRefl _) t) e.wk.wk
  exact (congrMul (pw_succ _ _) (.eqRefl _)).eqTrans
    (mul_assoc _ _ _)

#print axioms baseline
#print axioms extension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerChoice

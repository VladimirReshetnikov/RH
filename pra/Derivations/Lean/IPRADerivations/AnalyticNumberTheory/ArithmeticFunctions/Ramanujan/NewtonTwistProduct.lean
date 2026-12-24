import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistBound
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.ProdLemmas

/-! # A common multiple for the positive twists

Multiply over 1 ≤ e < t, then raise to the twentieth power of
N+t+3. Each powered term divides the result. For t = 0 and t = 1
the empty product also satisfies the size estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N e t : PTm n}

def termBody : PTm 2 := term (var 1) (succ (var 0))

def twistProduct (N t : PTm n) := ap2 (prodF termBody) (pred t) N

def charge (N t : PTm n) := pw (twistProduct N t) (pw (N+t+num 3) (num 20))

ipra_subst twistProduct [subst_ap2]
ipra_subst charge [pw,subst_ap2,subst_twistProduct]

theorem term_at (N i : PTm n) :
    Γ ⊢[PRAAx] inst2 termBody i N ≐ term N (succ i) := by
  ipra_eval! [termBody,subst_term]

private theorem term_at_bounds (hN : Γ ⊢[PRAAx] le (num 6) N) {i : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (pred t)) :
    let u := inst2 termBody i N
    Γ ⊢[PRAAx] le one u ⋏ le u (pw two (num 4*pw (N+t+num 3) (num 6))) := by
  have h := term_bounds hN (Common.one_le_succ i) (le_trans hi (Common.predecessor_le t))
  have eq := (term_at (Γ := Γ) N i).eqSymm
  exact .andI (le_congr (.eqRefl _) eq h.andE₁) (le_congr eq (.eqRefl _) h.andE₂)

theorem product_bounds (t : PTm n) (hN : Γ ⊢[PRAAx] le (num 6) N) :
    Γ ⊢[PRAAx] le one (twistProduct N t) ⋏
      le (twistProduct N t) (pw two (num 4*pw (N+t+num 3) (num 7))) := by
  let y := N+t+num 3
  let k := num 4*pw y (num 6)
  refine .andI ?_ ?_
  · refine prod_one_le_bounded termBody N (pred t) ?_
    ipra_enter [hi] with [hN] using [subst_inst2]
    exact (term_at_bounds hN hi).andE₁
  have cap : Γ ⊢[PRAAx] le (twistProduct N t) (pw (pw two k) (pred t)) := by
    refine prod_le_pow_of_bounded termBody N (pred t) (pw two k) ?_
    ipra_enter [hi] with [hN] using [subst_inst2,k,y,pw,subst_ap2]
    exact (term_at_bounds hN hi).andE₂
  have small : Γ ⊢[PRAAx] le (pred t) y :=
    le_trans (Common.predecessor_le t) (le_trans (le_add_left _ _) (le_add_right _ _))
  have eq := (pw_pow (Γ := Γ) two k y).eqTrans (congrAp2 powF
    ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (pw_succ y (num 6)).eqSymm)) (.eqRefl _))
  exact le_trans cap (le_congr (.eqRefl _) eq (pw_le_pw_exp (pw_one_le Common.one_le_two k) small))

theorem charge_bounds (t : PTm n) (hN : Γ ⊢[PRAAx] le (num 6) N) :
    Γ ⊢[PRAAx] le one (charge N t) ⋏
      le (charge N t) (pw two (num 4*pw (N+t+num 3) (num 27))) := by
  let y := N+t+num 3
  have h := product_bounds t hN
  refine .andI (pw_one_le h.andE₁ _) (le_congr (.eqRefl _) ?_ (pw_le_pw (pw y (num 20)) h.andE₂))
  refine (pw_pow _ _ _).eqTrans (congrAp2 powF ?_ (.eqRefl _))
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) ((pw_add y (num 7) (num 20)).eqSymm.eqTrans
    (congrAp2 powF (by ipra_ring) (.eqRefl y))))

theorem factor_dvd_charge (N : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (het : Γ ⊢[PRAAx] lt e t) :
    Γ ⊢[PRAAx] dvd (pw (term N e) (pw (N+t+num 3) (num 20))) (charge N t) := by
  have up := Common.le_pred_of_lt het
  have hi := Common.pred_lt_of_le (le_trans he up) up
  refine Common.pw_dvd_of_dvd _ (dvd_congr_left ?_ (dvd_prod_at termBody (x := N) hi))
  exact (term_at _ _).eqTrans (by ipra_rw [← Common.pos_of_one_le he])

#print axioms term_at
#print axioms product_bounds
#print axioms charge_bounds
#print axioms factor_dvd_charge

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

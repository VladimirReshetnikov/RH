import IPRADerivations.Foundations.PowerTactics

/-! # A dyadic bound for exponential samples with a quadratic exponent

For a rectangular array with dimensions bounded by N, the number of
entries in q blocks is at most qN². Bound a quadratic function of this
count, allow one unit of sampling error, and square the resulting cap. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.QuadraticExponentialBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {x m N q C K : PTm n}

def cap (x : PTm n) := pw two (one + num 8*pw x (num 49))

ipra_subst cap

theorem square (hx : Γ ⊢[PRAAx] le (num 1600) x)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (hn : Γ ⊢[PRAAx] le N (num 20*m*pw x (num 5))) :
    Γ ⊢[PRAAx] le (N*N) (pw x (num 12)) := by
  have cost := mul_le_mul_right (num 400 * pw x (num 10)) hm
  exact le_trans (Common.mul_le_mul hn hn)
    (le_trans (le_congr (by ipra_pow_eq) (by ipra_pow_eq) cost)
      (le_congr (.eqRefl (num 1600 * pw x (num 11))) (by ipra_pow_eq)
        (mul_le_mul_right _ hx)))

theorem charge (hx : Γ ⊢[PRAAx] le one x) (hc : Γ ⊢[PRAAx] le C x)
    (hq : Γ ⊢[PRAAx] le q (pw x (num 12))) (hs : Γ ⊢[PRAAx] le (N*N) (pw x (num 12))) :
    Γ ⊢[PRAAx] le (C * pw (q*(N*N)+one) two) (num 4*pw x (num 49)) := by
  have entries : Γ ⊢[PRAAx] le (q*(N*N)) (pw x (num 24)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul hq hs)
  have size : Γ ⊢[PRAAx] le (q*(N*N)+one) (two*pw x (num 24)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.add_le_add entries (pw_one_le hx (num 24)))
  exact le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul hc (pw_le_pw two size))

theorem sample_cost (hk : Γ ⊢[PRAAx] le K (num 4*pw x (num 49))) :
    Γ ⊢[PRAAx] le (pw (num 3) K + one) (cap x) := by
  have low : Γ ⊢[PRAAx] le (num 3) (pw two two) := by ipra_pow_le
  have size := le_trans (pw_le_pw K low) (pw_le_pw_exp (pw_one_le Common.one_le_two two) hk)
  let W := pw (pw two two) (num 4*pw x (num 49))
  have positive : Γ ⊢[PRAAx] le one W := pw_one_le (pw_one_le Common.one_le_two two) _
  have scale : Γ ⊢[PRAAx] two*W ≐ cap x := by
    unfold cap W
    exact (congrMul (pw_one two).eqSymm (pw_pow _ _ _)).eqTrans
      ((pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
  exact le_trans (Common.add_le_add size positive) (le_congr (by ipra_ring) scale (le_refl (two*W)))

theorem cap_square (hx : Γ ⊢[PRAAx] le (num 18) x) :
    Γ ⊢[PRAAx] le (cap x * cap x) (pw two (pw x (num 50))) := by
  let t := one + num 8*pw x (num 49)
  have pos := pw_one_le (le_trans (Common.one_le_succ (num 17)) hx) (num 49)
  have lim : Γ ⊢[PRAAx] le (t+t) (num 18*pw x (num 49)) := by
    unfold t
    ipra_le 2*sl pos
  exact le_congr (pw_add _ t t) (.eqRefl _)
    (pw_le_pw_exp Common.one_le_two (le_trans lim
      (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right _ hx))))

#print axioms subst_cap
#print axioms square
#print axioms charge
#print axioms sample_cost
#print axioms cap_square

end LeanProofs.IPRA.Analysis.QuadraticExponentialBudget

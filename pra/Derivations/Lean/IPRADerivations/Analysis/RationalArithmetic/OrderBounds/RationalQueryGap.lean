import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.Header
import IPRADerivations.Core.SubstCommand

/-! # A computable margin above one for rational queries

For a > b > 0, the rate ⌈b/(a−b)⌉ certifies a/b ≥ 1 + 1/rate.
The certificate uses integer inequalities and requires no reduction of a/b. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalQueryGap

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A denominator-independent margin. For ratio at least 3/2, rate two
works on every presentation a/b. -/
def gap (rate a b : PTm n) : Fm PTm n := le b a ⋏ le (succ rate*b) (rate*a)
ipra_subst gap [subst_le,PTm.subst_mul,PTm.subst_succ]

/-- The least positive integer R with a/b ≥ 1+1/R when a>b>0. -/
def rate (a b : PTm n) : PTm n := succ (quo (pred b) (monus a b))

theorem query_gap (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] gap (rate a b) a b := by
  let x := monus a b
  have raw := Division.lt_mul_succ_quo (x := pred b) (Common.pos_of_one_le (Common.one_le_monus_of_lt b a ha))
  have pay : Γ ⊢[PRAAx] le b (rate a b*x) :=
    le_congr (Common.pos_of_one_le hb).eqSymm (mul_comm x (rate a b)) raw
  have real := le_of_lt ha
  let r := rate a b
  have split : Γ ⊢[PRAAx] r*a ≐ r*b+r*x := (congrMul (.eqRefl r) (eq_add_of_le real)).eqTrans (by ipra_ring)
  exact .andI real (le_congr (by ipra_ring) split.eqSymm (add_le_add_left (r*b) pay))

#print axioms query_gap

end LeanProofs.IPRA.Analysis.RationalQueryGap

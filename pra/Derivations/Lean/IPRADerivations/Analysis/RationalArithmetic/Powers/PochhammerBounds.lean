import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.Pochhammer
import IPRADerivations.Foundations.StrictBinaryLength

/-! # Factorial intervals and their binary sizes

The rising factorial starting at m+1 is the interval product between
m! and (m+k)!. For a symmetric interval around b, raising this product
to a power that keeps the total multiplicity ≤ b costs at most b
factors bounded by 2b. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.Pochhammer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos factorial_interval)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength
  strictBinaryLength_positive le_two_pow_strictBinaryLength)
open GaussianRootScheduleOrder (unit_mul_bound)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b r e : PTm n}

theorem bounds (m k : PTm n) :
    Γ ⊢[PRAAx] le (pw (succ m) k) (poch (succ m) k) ⋏ le (poch (succ m) k) (pw (m+k) k) := by
  have h := factorial_interval (Γ := Γ) m k
  have pos := Common.one_le_of_pos (fact_pos (Γ := Γ) m)
  have e := (mul_comm _ _).eqTrans (poch_fact (Γ := Γ) m k)
  exact .andI (Common.mul_cancel_le pos (le_congr (.eqRefl _) e.eqSymm h.andE₁))
    (Common.mul_cancel_le pos (le_congr e.eqSymm (.eqRefl _) h.andE₂))

theorem factorial_power (k : PTm n) : Γ ⊢[PRAAx] le (fact k) (pw k k) :=
  le_congr (poch_one k) (congrAp2 powF (.eqRefl k) (zero_add _)) (bounds zero k).andE₂

def centered (b r : PTm n) := poch (succ (monus b r)) (r+r)

ipra_subst centered [poch,Products.P,subst_ap2]

theorem centered_factorial (hr : Γ ⊢[PRAAx] le r b) :
    Γ ⊢[PRAAx] centered b r * fact (monus b r) ≐ fact (b+r) := by
  have e : Γ ⊢[PRAAx] monus b r + (r+r) ≐ b+r := by ipra_lc - natEq (eq_add_of_le hr)
  exact (poch_fact _ _).eqTrans (congrAp2 factF e (.eqRefl _))

theorem centered_bounds (hr : Γ ⊢[PRAAx] le r b) (he : Γ ⊢[PRAAx] le ((r+r)*e) b) :
    Γ ⊢[PRAAx] le one (pw (centered b r) e) ⋏
      le (pw (centered b r) e) (pw (two*b) b) := by
  have h := bounds (Γ := Γ) (monus b r) (r+r)
  have pos := le_trans (pw_one_le (Common.one_le_succ _) _) h.andE₁
  have base : Γ ⊢[PRAAx] le (monus b r + (r+r)) (two*b) := by
    ipra_le! with [eq_add_of_le hr,hr]
  have low := pw_le_pw e (le_trans h.andE₂ (pw_le_pw _ base))
  refine .andI (pw_one_le pos e) ?_
  ipra_cases zero_or_succ b as [empty,large] with [low,he]
  · have z := le_antisymm (le_congr (.eqRefl _) empty he) (zero_le _)
    exact le_congr (.eqRefl _) ((pw_pow _ _ _).eqTrans (congrAp2 powF (z.eqTrans empty.eqSymm)
      (.eqRefl _))) low
  have hb := Common.one_le_mul _ _ Common.one_le_two (Common.one_le_of_pos large)
  exact le_trans (le_congr (.eqRefl _) (pw_pow _ _ _) low) (pw_le_pw_exp hb he)

theorem interval_bits (hr : Γ ⊢[PRAAx] le r b) (he : Γ ⊢[PRAAx] le ((r+r)*e) b) :
    Γ ⊢[PRAAx] le one (fact (two*b) * pw (centered b r) e) ⋏
      le (fact (two*b) * pw (centered b r) e) (pw two (num 6*b*strictBinaryLength b)) := by
  have h := centered_bounds hr he
  refine .andI (Common.one_le_mul _ _ (Common.one_le_of_pos (fact_pos _)) h.andE₁) ?_
  have cost := le_congr (.eqRefl _) (pw_add _ _ _).eqSymm
    (Common.mul_le_mul (factorial_power (two*b)) h.andE₂)
  have width := unit_mul_bound (le_congr (.eqRefl _) (pw_one two).eqSymm (le_refl _))
    (le_two_pow_strictBinaryLength (Γ := Γ) b)
  have high := le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw (two*b+b) width)
  refine le_trans (le_trans cost high) (pw_le_pw_exp Common.one_le_two ?_)
  ipra_le! with [mul_le_mul_left (num 3*b) (strictBinaryLength_positive (Γ := Γ) b)]

#print axioms bounds
#print axioms centered_factorial
#print axioms interval_bits

end LeanProofs.IPRA.Analysis.Pochhammer

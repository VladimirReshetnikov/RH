import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicCutoffBounds
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus

/-! # Lower bounds for a harmonic logarithm at a dyadic cutoff

It suffices to pay for the lower endpoint of the dyadic interval.
The rounded multiple may be arbitrarily far above that endpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.CeilingDivision (leastCutoffMultiple least_cutoff_multiple_bounds)
open GRH (blog lt_blog_all)
open GRH.PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open GRH.PrimeRemainderHarmonicBound (logNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_log_lower (M F X K r : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (low : Γ ⊢[PRAAx] le (pw two K) X)
    (paid : Γ ⊢[PRAAx] le (M*pw two K) F)
    (room : Γ ⊢[PRAAx] le (two*r+two) K) :
    Γ ⊢[PRAAx] le (r*F) (logNum M F X) := by
  have h := (cutoff_log_dyadic_bounds M F X K (succ (blog X)) hM low
    (le_of_lt (lt_blog_all X))).andE₁
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le sl h + 2*sl paid + 𝔞 F*sl room

/-- On a mesh covering the full argument, a dyadic floor of 34
gives a harmonic logarithm of at least 16. -/
theorem log_lower (M F b : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (wide : Γ ⊢[PRAAx] le (pw two (num 34)) b)
    (paid : Γ ⊢[PRAAx] le (M*b) F) :
    Γ ⊢[PRAAx] le (num 16*F) (logNum M F b) :=
  cutoff_log_lower M F b (num 34) (num 16) hM wide
    (le_trans (mul_le_mul_left M wide) paid) (by ipra_le!)

theorem rounded_log_lower (M D K r : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D) (room : Γ ⊢[PRAAx] le (two*r+two) K) :
    let X := leastCutoffMultiple (pw two K) D
    let F := fact (succ (M*pw two (succ K)))
    Γ ⊢[PRAAx] le one F ⋏ le (r*F) (logNum M F X) := by
  intro X F
  have low := (least_cutoff_multiple_bounds (pw two K) D hD).andE₂.andE₁
  have den := PsiModulus.le_fact (Γ := Γ) (succ (M*pw two (succ K)))
  have paid := le_trans (mul_le_mul_left M (pw_le_pw_exp Common.one_le_two (le_succ_self K)))
    (le_trans (le_succ_self _) den)
  exact .andI (le_trans (Common.one_le_succ _) den) (cutoff_log_lower M F X K r hM low paid room)

#print axioms cutoff_log_lower
#print axioms log_lower
#print axioms rounded_log_lower

end LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower

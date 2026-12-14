import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrincipalUnits
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Core.RewriteTactics

/-! Solve x ∓ (ap)^(t+1) x = b at precision p^h.

The natural representative a = p^h − 1 gives the signed base −p.
For π = p, the divisors 1 − π^(n−1) and 1 − π^n / p² use the difference
at n = t+2 and n = t+3, respectively. For π² = −p the first divisor
uses the difference at n = 2t+3, the second (with denominator p)
uses the sum at n = 2t+4. The exceptional degree two divisor is 2. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def differenceSolution (p h t a b : PTm n) :=
  principalSolution p h (pred (pw p h) * (a * pw (a*p) t)) b
ipra_subst differenceSolution [subst_principalSolution]

def sumSolution (p h t a b : PTm n) :=
  principalSolution p h (a * pw (a*p) t) b
ipra_subst sumSolution [subst_principalSolution]

private theorem difference_balance (p t a x M : PTm n) (hM : Γ ⊢[PRAAx] le two M) :
    Γ ⊢[PRAAx] rem ((one + p*(pred M * (a * pw (a*p) t))) * x + pw (a*p) (succ t) * x) M ≐
      rem x M := by
  have pos := Euler.N_pos hM
  refine (congrAp2 remF ?_ (.eqRefl M)).eqTrans
    (Division.div_mod_add_mul (x := x) (k := pw (a*p) (succ t) * x) pos).andE₂
  ipra_rw [pw_succ (a*p) t]
  ipra_lc -𝔞 (pw (a*p) t * (a*p) * x) * natEq pos

private theorem sum_balance (p t a x : PTm n) :
    Γ ⊢[PRAAx] (one + p*(a * pw (a*p) t)) * x ≐ x + pw (a*p) (succ t) * x := by
  ipra_rw [pw_succ (a*p) t]
  ipra_ring

theorem difference_solution (p h t a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    let x := differenceSolution p h t a b
    Γ ⊢[PRAAx] rem x (pw p h) ≐ rem (b + pw (a*p) (succ t)*x) (pw p h) := by
  intro x
  have hm := le_trans hp (le_base_pw hh)
  exact (difference_balance p t a x _ hm).eqSymm.eqTrans
    (rem_add_congr (Euler.N_pos hm) (principal_solution _ _ _ _ hp hh) (.eqRefl _))

theorem sum_solution (p h t a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    let x := sumSolution p h t a b
    Γ ⊢[PRAAx] rem (x + pw (a*p) (succ t)*x) (pw p h) ≐ rem b (pw p h) := by
  intro x
  exact (congrAp2 remF (sum_balance p t a x).eqSymm (.eqRefl _)).eqTrans
    (principal_solution _ _ _ _ hp hh)

theorem difference_solution_unique (p h t a b x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) (hx : Γ ⊢[PRAAx] lt x (pw p h))
    (e : Γ ⊢[PRAAx] rem x (pw p h) ≐ rem (b + pw (a*p) (succ t)*x) (pw p h)) :
    Γ ⊢[PRAAx] x ≐ differenceSolution p h t a b := by
  have hm := le_trans hp (le_base_pw hh)
  exact principal_solution_unique p h _ b x hp hh hx
    (rem_of_balanced_add (Euler.N_pos hm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      ((difference_balance p t a x _ hm).eqTrans e))

theorem sum_solution_unique (p h t a b x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) (hx : Γ ⊢[PRAAx] lt x (pw p h))
    (e : Γ ⊢[PRAAx] rem (x + pw (a*p) (succ t)*x) (pw p h) ≐ rem b (pw p h)) :
    Γ ⊢[PRAAx] x ≐ sumSolution p h t a b :=
  principal_solution_unique p h _ b x hp hh hx
    ((congrAp2 remF (sum_balance p t a x) (.eqRefl _)).eqTrans e)

theorem difference_solution_residue (p h t a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem (differenceSolution p h t a b) p ≐ rem b p :=
  principal_residue p h (pred (pw p h) * (a * pw (a*p) t)) b _ hp hh
    (principal_solution _ _ _ _ hp hh)

theorem sum_solution_residue (p h t a b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem (sumSolution p h t a b) p ≐ rem b p :=
  principal_residue p h (a * pw (a*p) t) b _ hp hh (principal_solution _ _ _ _ hp hh)

#print axioms subst_differenceSolution
#print axioms subst_sumSolution
#print axioms difference_solution
#print axioms sum_solution
#print axioms difference_solution_unique
#print axioms sum_solution_unique
#print axioms difference_solution_residue
#print axioms sum_solution_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

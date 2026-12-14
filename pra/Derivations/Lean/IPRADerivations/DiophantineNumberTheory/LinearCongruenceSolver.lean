import IPRADerivations.DiophantineNumberTheory.LinearCongruence
import IPRADerivations.Analysis.RationalArithmetic.RationalArithmetic
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-! # A bounded representative for a solvable linear congruence

Bézout's identity supplies two candidates with opposite signs. Test the
positive candidate, choose the other when the test fails, and reduce
the result modulo q. The program uses only q, c and B. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def solve (q c B : PTm n) :=
  let X := Bezout.cur one zero (succ q) c q * quo B (gcd c q)
  let test := eqb (rem (c * X) q) (rem B q)
  rem (select test (pred q * X) X) q

theorem subst_solve {m : ℕ} (σ : Fin n → PTm m) (q c B : PTm n) :
    Syn.subst σ (solve q c B) = solve (Syn.subst σ q) (Syn.subst σ c) (Syn.subst σ B) := by
  simp only [solve,subst_select,subst_eqb,rem,quo,subst_ap2,Bezout.subst_cur,gcd,subst_ex2,
    PTm.subst_succ,PTm.subst_pred,PTm.subst_mul]

theorem solve_lt (q c B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (solve q c B) q :=
  (div_mod_at (Common.pos_of_one_le hq)).andE₂

private theorem choose_solution (q c B X Y : PTm n)
    (options : Γ ⊢[PRAAx] (rem (c * X) q ≐ rem B q) ⋎ (rem (c * Y) q ≐ rem B q)) :
    Γ ⊢[PRAAx] rem (c * select (eqb (rem (c * X) q) (rem B q)) Y X) q ≐ rem B q := by
  ipra_cases (eq_or_ne (rem (c * X) q) (rem B q)) as [hit,miss] with [options]
  · ipra_rw [select_one _ _ _ (eqb_of_eq hit)] using [rem]
    exact hit
  · ipra_rw [select_zero _ _ _ (eqb_of_ne miss)] using [rem]
    ipra_cases options as [bad,good] with [miss]
    · exact .botE _ (miss.impE bad)
    · exact good

theorem solve_of_divisible (q c B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] le one c) (div : Γ ⊢[PRAAx] dvd (gcd c q) B) :
    Γ ⊢[PRAAx] rem (c * solve q c B) q ≐ rem B q := by
  have pos := Common.pos_of_one_le hq
  refine (rem_mul_congr2 pos (.eqRefl _) (Division.rem_idempotent pos)).eqTrans ?_
  exact choose_solution _ _ _ _ _ (congruence_solvable (Common.pos_of_one_le hc) pos div)

theorem solve_of_witness (q c B Z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] le one c) (eq : Γ ⊢[PRAAx] rem (c * Z) q ≐ rem B q) :
    Γ ⊢[PRAAx] rem (c * solve q c B) q ≐ rem B q :=
  solve_of_divisible q c B hq hc
    (congruence_necessary (Common.pos_of_one_le hc) (Common.pos_of_one_le hq) eq)

#print axioms subst_solve
#print axioms solve_lt
#print axioms solve_of_divisible
#print axioms solve_of_witness

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

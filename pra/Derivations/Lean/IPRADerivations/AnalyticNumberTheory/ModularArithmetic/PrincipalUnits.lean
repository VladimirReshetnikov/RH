import IPRADerivations.AnalyticNumberTheory.Riemann.PrimeCriteria.PowerResidue
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.Totient
import IPRADerivations.Foundations.CrtCoprime
import IPRADerivations.Core.LogicTactics

/-! Inversion of a principal unit at finite precision.
For any base p ≥ 2, a factor 1 + p r is invertible modulo every positive
power of p. Dividing by it preserves the first residue of the dividend. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.QuarticStep (congrGcd)
open LeanProofs.IPRA.Foundations.CrtCoprime (rem_down)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem principal_coprime (p h r : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] gcd (one + p*r) (pw p h) ≐ one := by
  have reduce : Γ ⊢[PRAAx] rem (one + p*r) p ≐ one :=
    (Division.div_mod_add_mul (Euler.N_pos hp)).andE₂.eqTrans (Euler.rem_small hp hp)
  have base := Euler.cop_of_rem hp
    ((congrGcd reduce (.eqRefl p)).eqTrans (PowerResidue.gcd_one_left p))
  exact Totient.coprime_pow (Common.pos_of_one_le (le_add_right one _)) base h

theorem principal_inverse (p h r : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem ((one + p*r) * PowerResidue.inv (one + p*r) (pw p h)) (pw p h) ≐
      rem one (pw p h) :=
  PowerResidue.inv_spec (le_trans hp (le_base_pw hh)) (principal_coprime p h r hp)

def principalSolution (p h r b : PTm n) :=
  PowerResidue.res (one + p*r) (pw p h) b
@[simp] theorem subst_principalSolution {m : ℕ} (σ : Fin n → PTm m) (p h r b : PTm n) :
    Syn.subst σ (principalSolution p h r b) =
      principalSolution (Syn.subst σ p) (Syn.subst σ h) (Syn.subst σ r) (Syn.subst σ b) := by
  simp only [principalSolution, PowerResidue.res, rem, pw, subst_ap2, PowerResidue.inv,
    PowerResidue.bS, PowerResidue.bT, PowerResidue.bC, Bezout.subst_cur, subst_eqb, gcd, subst_ex2,
    PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

theorem principal_solution_lt (p h r b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] lt (principalSolution p h r b) (pw p h) :=
  PowerResidue.res_lt (le_trans hp (le_base_pw hh))

theorem principal_solution (p h r b : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] rem ((one + p*r) * principalSolution p h r b) (pw p h) ≐ rem b (pw p h) :=
  PowerResidue.res_spec (le_trans hp (le_base_pw hh)) (principal_coprime p h r hp)

theorem principal_solution_unique (p h r b x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h) (hx : Γ ⊢[PRAAx] lt x (pw p h))
    (e : Γ ⊢[PRAAx] rem ((one + p*r) * x) (pw p h) ≐ rem b (pw p h)) :
    Γ ⊢[PRAAx] x ≐ principalSolution p h r b :=
  PowerResidue.res_unique (le_trans hp (le_base_pw hh)) (principal_coprime p h r hp) hx e

theorem principal_residue (p h r b x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hh : Γ ⊢[PRAAx] le one h)
    (e : Γ ⊢[PRAAx] rem ((one + p*r) * x) (pw p h) ≐ rem b (pw p h)) :
    Γ ⊢[PRAAx] rem x p ≐ rem b p := by
  have pos := Euler.N_pos hp
  have div := dvd_of_eq' pos ((congrAp2 powF (Common.pos_of_one_le hh) (.eqRefl p)).eqTrans
    ((pw_succ _ _).eqTrans (mul_comm _ _)))
  have low := rem_down pos (Euler.N_pos (le_trans hp (le_base_pw hh))) div e
  have eq : Γ ⊢[PRAAx] (one + p*r) * x ≐ x + p*(r*x) := by ipra_ring
  exact ((Division.div_mod_add_mul pos).andE₂.eqSymm.eqTrans
    (congrAp2 remF eq.eqSymm (.eqRefl p))).eqTrans low

#print axioms principal_coprime
#print axioms principal_inverse
#print axioms subst_principalSolution
#print axioms principal_solution_lt
#print axioms principal_solution
#print axioms principal_solution_unique
#print axioms principal_residue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

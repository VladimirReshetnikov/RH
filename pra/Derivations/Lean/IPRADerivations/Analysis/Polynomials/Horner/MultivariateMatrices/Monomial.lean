import IPRADerivations.Analysis.Polynomials.Horner.SparseMatrices.Evaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowers

/-!
# Ordered monomials in matrix variables

The first t factors are multiplied on the right, in increasing
variable order. A marker k omits one factor. Setting k=t evaluates
the whole monomial without an omission.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalCyclicAction (power subst_power power_integral)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m p C E X k t i s : PTm n}

def factor (m E X i : PTm n) := power (entry X i) m (entry E i)
ipra_subst factor [subst_power,subst_entry]

private def update (m E X k i A : PTm n) :=
  condVal (eqb i k) A (matMul A (factor m E X i) m m m)
ipra_subst update [subst_condVal,subst_eqb,subst_matMul,subst_factor]

private def step : PTm 3 :=
  let a := sndT (var (n := 3) 2)
  update (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)) (var 0) (var 1)

def monomial (m C E X k t : PTm n) :=
  ap2 (rec2 (fstT (var 0)) step) t (pairT C (pairT (pairT m E) (pairT X k)))
ipra_subst monomial

theorem monomial_zero (m C E X k : PTm n) :
    Γ ⊢[PRAAx] monomial m C E X k zero ≐ C := by
  ipra_eval [monomial]

private theorem monomial_succ (m C E X k i : PTm n) :
    Γ ⊢[PRAAx] monomial m C E X k (succ i) ≐ update m E X k i (monomial m C E X k i) := by
  ipra_eval [monomial,step,subst_update]

theorem omit_factor (m C E X k : PTm n) :
    Γ ⊢[PRAAx] monomial m C E X k (succ k) ≐ monomial m C E X k k :=
  (monomial_succ _ _ _ _ _ _).eqTrans (condVal_one (eqb_of_eq (.eqRefl _)))

theorem include_factor (m C E X : PTm n) (ne : Γ ⊢[PRAAx] neg (i ≐ k)) :
    Γ ⊢[PRAAx] monomial m C E X k (succ i) ≐ matMul (monomial m C E X k i) (factor m E X i) m m m :=
  (monomial_succ _ _ _ _ _ _).eqTrans (condVal_zero (eqb_of_ne ne))

def integralPoint (p m X s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    integralRect (Syn.shift p) (entry (Syn.shift X) (var 0)) (Syn.shift m) (Syn.shift m))
ipra_subst integralPoint [subst_integralRect,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem integralPoint_at (a : Γ ⊢[PRAAx] integralPoint p m X s) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] integralRect p (entry X i) m m := by
  ipra_elim a at i with [hi] using [integralPoint,subst_integralRect,subst_entry]

theorem monomial_integral (E k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] integralRect p C m m) (a : Γ ⊢[PRAAx] integralPoint p m X s) :
    Γ ⊢[PRAAx] integralRect p (monomial m C E X k s) m m := by
  ipra_binduct_upto s using [subst_integralRect,subst_monomial]
  · ipra_rw [monomial_zero] using [subst_integralRect]
    exact c
  · ipra_step [ih,hi] with [hp,a] using [subst_prime,subst_integralPoint,subst_integralRect,subst_monomial]
    ipra_scope i sh _
    ipra_cases eq_or_ne i (sh k) as [hit,miss] with [hp,a,ih,hi]
    · ipra_rw [monomial_succ] using [subst_integralRect]
      unfold update
      ipra_rw [condVal_one (eqb_of_eq hit)] using [subst_integralRect]
      exact ih
    · ipra_rw [include_factor _ _ _ _ miss] using [subst_integralRect]
      exact integralRect_matMul _ _ _ _ _ _ hp ih (power_integral _ _ _ _ hp (integralPoint_at a hi))

#print axioms monomial_zero
#print axioms omit_factor
#print axioms include_factor
#print axioms integralPoint_at
#print axioms monomial_integral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

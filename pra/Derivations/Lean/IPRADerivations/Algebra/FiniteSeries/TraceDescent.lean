import IPRADerivations.Algebra.FiniteSeries.TraceAtOne
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.InverseScalarAction

/-! # Recover a common value on the nonidentity powers of a root

Write m = t+1. When t has inverse u modulo q, the common value of
a polynomial on the t nonidentity powers is the scalar
u (m A₀ − A(1)). Its code uses only the coefficients and q, t, u.
The choice of root and the surrounding extension do not enter it. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceScalar (q t u A : PTm n) :=
  u * (entry A zero * succ t + pred q * traceAtOne A (succ t))
ipra_subst traceScalar [subst_entry,subst_traceAtOne]

variable [Coefficients] [ModularCoefficients]

theorem recover_scalar (q F a b t u C V : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (inv : Γ ⊢[PRAAx] rem (t*u) q ≐ one)
    (eq : Γ ⊢[PRAAx] coeffAdd q F (coeffScale q F a V) (coeffScale q F t C) ≐ coeffScale q F b V) :
    Γ ⊢[PRAAx] coeffScale q F one C ≐ coeffScale q F (u*(b + pred q*a)) V := by
  have fixed (x A : PTm n) : Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F x A) ≐ coeffScale q F x A := by
    refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
    ipra_rw [one_mul] using [subst_coeffScale]
  have move := coeff_sub_of_add _ _ _ _ _ hq (fixed t C) (fixed a V) ((add_comm_vec _ _ _ _).eqTrans eq)
  refine (coeff_inverse_scale _ _ _ _ _ hq inv).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq)
  refine scalar_right_congr _ _ _ (move.eqTrans ?_)
  exact (sum_congr _ _ (.eqRefl _) (scale_mul _ _ _ _ _ hq)).eqTrans
    (scalar_add_vec _ _ _ _ _ hq).eqSymm

theorem trace_descent (q F R S Z A t u C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ t))
    (inv : Γ ⊢[PRAAx] rem (t*u) q ≐ one) :
    let f := doubleFoldBody traceRow
    let x := doubleFoldData q F (succ t) (traceArgs q F R S Z A)
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐
        coeffScale (Syn.shift q) (Syn.shift F) one (Syn.shift C))) →
    (Γ ⊢[PRAAx] coeffScale q F one C ≐ coeffScale q F (traceScalar q t u A) (coeffUnit q F R S)) := by
  intro f x same
  refine recover_scalar _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) inv ?_
  exact (sum_congr _ _ (trace_at_one q F R S Z A (succ t) hq hF hR).eqSymm (.eqRefl _)).eqTrans
    (uniform_trace _ _ _ _ _ _ _ _ hq hF hR hz same)

#print axioms recover_scalar
#print axioms trace_descent

end LeanProofs.IPRA.Algebra.FiniteSeries

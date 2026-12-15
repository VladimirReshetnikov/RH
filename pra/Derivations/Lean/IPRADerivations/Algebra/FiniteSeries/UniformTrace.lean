import IPRADerivations.Algebra.FiniteSeries.CharacterTrace
import IPRADerivations.Algebra.FiniteSeries.CoefficientBlocks
import IPRADerivations.Algebra.FiniteSeries.ConstantFold

/-! # A cyclic trace with a common value away from the identity

If a polynomial of degree less than m has the same value C at every
nonidentity power of Z, the sum of its value at 1 and (m−1)C equals
m times its constant coefficient. We need no inverse of m or m−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem fold_uniform_tail (f : PTm 2) (q F x t C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐
        coeffScale (Syn.shift q) (Syn.shift F) one (Syn.shift C))) :
    Γ ⊢[PRAAx] coeffSum f q F (succ t) x ≐
      coeffAdd q F (inst2 f zero x) (coeffScale q F t C) := by
  have tail : Γ ⊢[PRAAx] coeffSum (offB f) q F t (pairT one x) ≐ coeffScale q F t C := by
    refine (fold_constant_scale _ _ _ _ _ one C hq ?_).eqTrans ?_
    · ipra_enter [hi] using [subst_coeffScale]
      refine (inst2_offB_pair _ _ _ _).eqTrans (Prf.eqTrans ?_ (h.allOpen.wk.impE hi))
      exact congrInst2 _ (by ipra_ring) (.eqRefl _)
    · ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  have start : Γ ⊢[PRAAx] coeffSum f q F (succ t) x ≐ coeffSum f q F (one+t) x := by
    have e : Γ ⊢[PRAAx] succ t ≐ one+t := by ipra_ring
    ipra_rw [e] using [subst_coeffSum]
  have head := (coeff_sum_succ (Γ := Γ) f q F zero x).eqTrans
    ((sum_congr _ _ (coeff_sum_zero _ _ _ _) (.eqRefl _)).eqTrans (add_comm_vec _ _ _ _))
  refine start.eqTrans ((fold_split _ _ _ _ _ _ hq).eqTrans ?_)
  refine (sum_congr _ _ head (.eqRefl _)).eqTrans ((add_assoc_vec _ _ _ _ _ hq).eqTrans ?_)
  exact sum_congr _ _ (.eqRefl _) ((empty_add_fold _ _ _ _ _ hq).eqTrans tail)

theorem uniform_trace (q F R S Z A t C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ t)) :
    let f := doubleFoldBody traceRow
    let x := doubleFoldData q F (succ t) (traceArgs q F R S Z A)
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 f (succ (var 0)) (Syn.shift x) ≐
        coeffScale (Syn.shift q) (Syn.shift F) one (Syn.shift C))) →
    (Γ ⊢[PRAAx] coeffAdd q F (inst2 f zero x) (coeffScale q F t C) ≐
      coeffScale q F (entry A zero * succ t) (coeffUnit q F R S)) := by
  intro f x same
  refine (fold_uniform_tail f q F x t C (le_trans Common.one_le_two hq) same).eqSymm.eqTrans ?_
  exact character_trace _ _ _ _ _ _ _ hq hF hR (by ipra_le!) hz

#print axioms fold_uniform_tail
#print axioms uniform_trace

end LeanProofs.IPRA.Algebra.FiniteSeries

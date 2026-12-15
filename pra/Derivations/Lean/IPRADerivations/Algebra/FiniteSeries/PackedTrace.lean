import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.TraceDescent

/-! # Sum a packed polynomial over the Fourier points

The polynomial A can depend on the copy and the word, but must
be common to all m evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_trace_row (q F R S Z m A h : PTm n) :
    Γ ⊢[PRAAx] packedEval q F R S (coeffPower q F R S Z h) m A ≐
      inst2 (doubleFoldBody traceRow) h (doubleFoldData q F m (traceArgs q F R S Z A)) := by
  refine Prf.eqTrans ?_ (double_fold_at _ _ _ _ _ _).eqSymm
  refine fold_congr packedEvalTerm traceRow _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_crossData,subst_coeffPower,subst_traceArgs]
  exact (monic_eval_term _ _ _ _ _ _ _).eqTrans (trace_row_at _ _ _ _ _ _ _ _).eqSymm

theorem monic_trace [ModularCoefficients] (f : PTm 2) (q F R S Z m A x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (ev : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        inst2 packedEvalBody (Syn.shift A) (packedEvalData (Syn.shift q) (Syn.shift F)
          (Syn.shift R) (Syn.shift S)
          (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (var 0))
          (Syn.shift m)))) :
    Γ ⊢[PRAAx] coeffSum f q F m x ≐
      coeffScale q F (entry A zero * m) (coeffUnit q F R S) := by
  refine Prf.eqTrans ?_ (character_trace q F R S Z A m hq hF hR hm hz)
  refine fold_congr f (doubleFoldBody traceRow) _ _ _ _ _ ?_
  ipra_enter [hh] using [subst_doubleFoldData,subst_traceArgs]
  refine (ev.allOpen.wk.impE hh).eqTrans ((monic_eval_at _ _ _ _ _ _ _).eqTrans ?_)
  exact monic_trace_row _ _ _ _ _ _ _ _

theorem packed_trace_descent [ModularCoefficients] (q F R S Z A t u C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ t))
    (inv : Γ ⊢[PRAAx] rem (t*u) q ≐ one)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      inst2 packedEvalBody (Syn.shift A) (packedEvalData (Syn.shift q) (Syn.shift F)
        (Syn.shift R) (Syn.shift S)
        (coeffPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (succ (var 0)))
        (succ (Syn.shift t))) ≐ Syn.shift C)) :
    Γ ⊢[PRAAx] coeffScale q F one C ≐ coeffScale q F (traceScalar q t u A) (coeffUnit q F R S) := by
  refine trace_descent q F R S Z A t u C hq hF hR hz inv ?_
  ipra_enter [hi] with [hq] using [subst_doubleFoldData,subst_traceArgs,subst_coeffScale]
  have eq := (monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans (same.allOpen.wk.impE hi)
  refine (monic_trace_row _ _ _ _ _ _ _ _).eqSymm.eqTrans ?_
  exact (monic_eval_reduced _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqSymm.eqTrans
    (scalar_right_congr _ _ _ eq)

#print axioms packed_trace_descent
#print axioms monic_trace_row
#print axioms monic_trace

end LeanProofs.IPRA.Algebra.FiniteSeries

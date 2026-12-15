import IPRADerivations.Algebra.FiniteSeries.PackedTrace
import IPRADerivations.Algebra.FiniteSeries.CyclicPoint
import IPRADerivations.Algebra.FiniteSeries.UnitReduction

/-! # A weighted trace over a separated cyclic group

If multiplying by B makes A agree with a constant C at all powers
of Z, the constant coordinate of BA recovers C. It suffices that
B has constant coefficient one and m is a unit. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open MonicCoefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_point_row (q F R S Z m A h : PTm n) :
    Γ ⊢[PRAAx] inst2 packedEvalBody A (cyclicPoint q F R S Z m h) ≐
      inst2 (doubleFoldBody traceRow) h (doubleFoldData q F m (traceArgs q F R S Z A)) :=
  (monic_eval_at _ _ _ _ _ _ _).eqTrans (monic_trace_row _ _ _ _ _ _ _ _)

theorem cyclic_weighted_trace [ModularCoefficients] [UnitReduction]
    (q F R S Z m u B D C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) q ≐ one) (base : Γ ⊢[PRAAx] entry B zero ≐ one)
    (same : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      let x := cyclicPoint (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
        (Syn.shift Z) (Syn.shift m) (var 0)
      coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift C)
        (inst2 packedEvalBody (Syn.shift B) x) ≐ inst2 packedEvalBody (Syn.shift D) x)) :
    Γ ⊢[PRAAx] coeffScale q F one C ≐ coeffScale q F (entry D zero) (coeffUnit q F R S) := by
  have pos := le_trans Common.one_le_two hq
  let x := doubleFoldData q F m (traceArgs q F R S Z B)
  let y := doubleFoldData q F m (traceArgs q F R S Z D)
  have h : Γ ⊢[PRAAx] coeffMul q F R S C (coeffScale q F (entry B zero*m) (coeffUnit q F R S)) ≐
      coeffScale q F (entry D zero*m) (coeffUnit q F R S) := by
    refine (mul_pair_congr q F R S (.eqRefl C)
      (character_trace _ _ _ _ _ B _ hq hF hR hm hz).eqSymm).eqTrans ?_
    refine Prf.eqTrans ?_ (character_trace _ _ _ _ _ D _ hq hF hR hm hz)
    refine fold_product (doubleFoldBody traceRow) (doubleFoldBody traceRow) q F R S C m x y pos ?_
    dsimp only [x,y]
    ipra_enter [hi] using [subst_doubleFoldData,subst_traceArgs]
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) (cyclic_point_row _ _ _ _ _ _ _ _).eqSymm).eqTrans ?_
    exact (same.allOpen.wk.impE hi).eqTrans (cyclic_point_row _ _ _ _ _ _ _ _)
  ipra_rw [base,one_mul,mul_comm (entry D zero) m] at h using [subst_coeffMul,subst_coeffScale,subst_entry]
  have he : Γ ⊢[PRAAx] coeffScale q F m (coeffScale q F one C) ≐
      coeffScale q F m (coeffScale q F (entry D zero) (coeffUnit q F R S)) := by
    refine (scalar_right_congr _ _ _ (UnitReduction.unit_action q F R S C hq hF hR).eqSymm).eqTrans ?_
    refine (coeff_scalar_left _ _ _ _ _ _ _ pos).eqSymm.eqTrans ?_
    exact (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans (h.eqTrans (scale_mul _ _ _ _ _ pos).eqSymm)
  have cancel (a V : PTm n) : Γ ⊢[PRAAx] coeffScale q F u (coeffScale q F m (coeffScale q F a V)) ≐
      coeffScale q F a V := by
    refine (coeff_inverse_scale _ _ _ _ _ pos inv).eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
    ipra_rw [one_mul] using [subst_coeffScale]
  exact (cancel one C).eqSymm.eqTrans ((scalar_right_congr _ _ _ he).eqTrans (cancel _ _))

#print axioms cyclic_point_row
#print axioms cyclic_weighted_trace

end LeanProofs.IPRA.Algebra.FiniteSeries

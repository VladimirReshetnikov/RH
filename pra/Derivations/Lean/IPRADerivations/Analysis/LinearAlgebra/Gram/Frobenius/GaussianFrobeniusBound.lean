import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianSquareBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadPairingFlat
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianRowBounds
import IPRADerivations.Core.SumOrder

/-! A square table whose entries have norm at most 1/d
has squared Frobenius norm at most one. Pay each term of
the flattened sum at the same denominator d². -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded qsub subst_bounded)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianPositiveDifferences (natural_order positive_trans)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalFiniteSum (sum_canonical)
open SpreadMatrixCompression (energy)
open SpreadPairingFlat (slot body expand body_at subst_slot subst_data)
open SpreadClassMass (add_prices pay subst_price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tiny (A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d * Syn.shift d) ⟶
    bounded (slot (Syn.shift A) (Syn.shift d) (var 0)) one (Syn.shift d))

ipra_subst tiny [Syn.subst_shift,Syn.shift_subst]

theorem energy_one (A d : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] tiny A d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint one) (energy A d d)) := by
  refine positive_congr (qsub_congr (.eqRefl _) (expand _ _ _ hd)) ?_
  refine pay one (d*d) _ (ap2 (sumF (var 1 : PTm 2)) (d*d) (one*one))
    (Common.one_le_mul _ _ hd hd) (sum_canonical _ _ _) ?_ ?_
  · refine add_prices body (var 1) _ _ _ _ ?_
    ipra_enter [hi] with [hd] using [subst_data,subst_price]
    ipra_scope t sh Δ shifting [d,A]
    have e : inst2 (var 1 : PTm 2) t (one*one) = one*one := by ipra_eval
    rw [e]
    ipra_rw [body_at] using [subst_price]
    exact cost_of_radius _ _ _ hd (h.allOpen.wk.impE hi)
  · ipra_rw [sum_const_param (d*d) (one*one), one_mul one]
    exact le_refl _

theorem energy_paid (A d : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] tiny A d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy A d d)) :=
  positive_trans (natural_order _ _ hd) (energy_one A d hd h)

#print axioms energy_one
#print axioms energy_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

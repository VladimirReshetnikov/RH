import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingFlat
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassRows
import IPRADerivations.Core.SumOrder

/-! A square table whose entries have norm at most 1/d
has squared Frobenius norm at most one. Pay each term of
the flattened sum at the same denominator d². -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd canonical)
open GaussianRationalMetric (bounded distanceBounded qsub subst_qsub subst_bounded)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open SpreadGramError (centered quotient centered_at sub_congr subst_centered subst_quotient)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadPairingFlat (slot data body expand body_at subst_slot subst_data)
open SpreadClassMass (price add_prices pay subst_price)
open SpreadProjectionPairing (gap sum_gap subst_gap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tiny (A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d * Syn.shift d) ⟶
    bounded (slot (Syn.shift A) (Syn.shift d) (var 0)) one (Syn.shift d))

ipra_subst tiny [Syn.subst_shift,Syn.shift_subst]

theorem energy_one (A d : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] tiny A d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint one) (massSq A d d)) := by
  refine positive_congr (sub_congr (.eqRefl _) (expand _ _ _ hd)) ?_
  refine pay one (d*d) _ (ap2 (sumF (var 1 : PTm 2)) (d*d) (one*one))
    (Common.one_le_mul _ _ hd hd) (sum_canonical _ _ _) ?_ ?_
  · refine add_prices body (var 1) _ _ _ _ ?_
    ipra_enter [hi] with [hd] using [subst_data,subst_price]
    ipra_scope t sh Δ shifting [d,A]
    have e : inst2 (var 1 : PTm 2) t (one*one) = one*one := by ipra_eval
    rw [e]
    ipra_rw [body_at] using [subst_price]
    exact cost_of_radius _ _ _ hd (h.allOpen.wk.impE hi)
  · exact le_congr (sum_const_param _ _).eqSymm (.eqRefl _)
      (le_congr (congrMul (.eqRefl _) (one_mul _)).eqSymm (.eqRefl _) (le_refl _))

theorem energy_paid (A d : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] tiny A d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (massSq A d d)) := by
  refine positive_congr ?_ (positive_add _ _ (SpreadGramError.natural_order _ _ hd) (energy_one A d hd h))
  ipra_gauss_eq

#print axioms energy_one
#print axioms energy_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkYoung
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTraceUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPairingFlat

/-! Sum the weighted deviation inequality over the complete square.
The identity matrix contributes exactly its dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianPositiveRealArithmetic (positive subst_positive positive_congr positive_zero positive_add)
open SpreadGramError (deviation subst_deviation deviation_at normalized_relation subst_relation
  unitTable subst_unitTable unit_at unit_dimension unit_right unit_star)
open SpreadMatrixTrace (trace_eq chain post)
open SpreadMatrixCompression (energy)
open SpreadPairingFlat (body data subst_data slot subst_slot body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem split (b h x y z u v w : PTm n) :
    Γ ⊢[PRAAx] qadd (balance b h x y z) (balance b h u v w) ≐
      balance b h (qadd x u) (qadd y v) (qadd z w) := by
  unfold balance
  ipra_gauss_eq

theorem total (a c f : PTm 2) (b h x y z N : PTm n)
    (e : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ positive (balance (Syn.shift b) (Syn.shift h)
      (inst2 a (var 0) (Syn.shift x)) (inst2 c (var 0) (Syn.shift y)) (inst2 f (var 0) (Syn.shift z))))) :
    Γ ⊢[PRAAx] positive (balance b h (sum a N x) (sum c N y) (sum f N z)) := by
  ipra_binduct_upto N using [subst_positive,subst_balance,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero,GaussianRationalFiniteSum.sum_zero,
      GaussianRationalFiniteSum.sum_zero] using [subst_positive,subst_balance]
    exact positive_congr (q := qzero) (by unfold balance; ipra_gauss_eq) positive_zero
  · ipra_step [ih,hi] using [subst_positive,subst_balance,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ,GaussianRationalFiniteSum.sum_succ,
      GaussianRationalFiniteSum.sum_succ] using [subst_positive,subst_balance]
    exact positive_congr (split _ _ _ _ _ _ _ _) (positive_add _ _ ih (e.allOpen.wk2.impE hi))

theorem identity (d : PTm n) :
    Γ ⊢[PRAAx] energy (unitTable d) d d ≐ naturalPoint d := by
  have star := unit_star (Γ := Γ) d
  exact (trace_eq (chain (post _ _ star) (unit_right _ _ star))).eqTrans (unit_dimension d)

private theorem transfer {b h x y z u v w : PTm n}
    (ex : Γ ⊢[PRAAx] x ≐ u) (ey : Γ ⊢[PRAAx] y ≐ v) (ez : Γ ⊢[PRAAx] z ≐ w)
    (e : Γ ⊢[PRAAx] positive (balance b h x y z)) :
    Γ ⊢[PRAAx] positive (balance b h u v w) := by
  ipra_rw [ex,ey,ez] at e using [subst_positive,subst_balance]
  exact e

theorem at_index (C d b h t : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) (ht : Γ ⊢[PRAAx] lt t (d*d)) :
    let D := deviation C d b h
    let I := unitTable d
    Γ ⊢[PRAAx] positive (balance (naturalPoint b) (naturalPoint h)
      (inst2 body t (data C C d)) (inst2 body t (data D D d)) (inst2 body t (data I I d))) := by
  intro D I
  have hi := (div_mod_at (x := t) (Common.pos_of_one_le hd)).andE₂
  have hj := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hd) ht
  refine transfer (body_at C C d t).eqSymm (body_at D D d t).eqSymm (body_at I I d t).eqSymm ?_
  refine cell b h (slot C d t) (slot D d t) (slot I d t) ?_
  exact (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl _)
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (deviation_at C d b h _ _ hi hj))).eqTrans
    ((normalized_relation _ _ _ _ hh).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (unit_at d _ _ hi hj).eqSymm))

theorem square_bound (C d b h : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] positive (balance (naturalPoint b) (naturalPoint h)
      (energy C d d) (energy (deviation C d b h) d d) (naturalPoint d)) := by
  let D := deviation C d b h
  let I := unitTable d
  have e : Γ ⊢[PRAAx] positive (balance (naturalPoint b) (naturalPoint h)
      (sum body (d*d) (data C C d)) (sum body (d*d) (data D D d)) (sum body (d*d) (data I I d))) := by
    refine total _ _ _ _ _ _ _ _ _ ?_
    ipra_enter [ht] with [hd,hh] using [D,I,subst_positive,subst_balance,subst_naturalPoint,
      subst_data,subst_deviation,subst_unitTable]
    exact at_index _ _ _ _ _ hd hh ht
  exact transfer (SpreadPairingFlat.expand C C d hd) (SpreadPairingFlat.expand D D d hd)
    ((SpreadPairingFlat.expand I I d hd).eqTrans (identity d)) e

#print axioms square_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkYoung

import IPRADerivations.Algebra.FiniteSeries.FoldExchange
import IPRADerivations.Algebra.FiniteSeries.CharacterProjection
import IPRADerivations.Foundations.FiniteSetExponential

/-! # The trace of a polynomial over a separated cyclic group

Sum the evaluations of a polynomial of degree less than m at the
m powers of Z. The trace is m times its constant coefficient, with
no inversion of m or assumptions about the other coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def traceArgs (q F R S Z A : PTm n) := pairT (geomArgs q F R S Z) A
omit [Coefficients] in
ipra_subst traceArgs [subst_geomArgs]

private def traceColumn : PTm 2 :=
  let i := fstT (var 1)
  let a := sndT (var 1)
  let x := fstT a
  let q := fstT (fstT x)
  let F := sndT (fstT x)
  let R := fstT (fstT (sndT x))
  let S := sndT (fstT (sndT x))
  let Z := sndT (sndT x)
  coeffScale q F (entry (sndT a) i)
    (coeffPower q F R S (coeffPower q F R S Z i) (var 0))

private theorem column_at (q F R S Z A i h : PTm n) :
    Γ ⊢[PRAAx] inst2 traceColumn h (pairT i (traceArgs q F R S Z A)) ≐
      coeffScale q F (entry A i) (coeffPower q F R S (coeffPower q F R S Z i) h) := by
  ipra_eval [traceColumn,traceArgs,geomArgs,subst_coeffPower,subst_coeffScale,subst_entry]

private theorem column_sum (q F R S Z A m i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffSum traceColumn q F m (pairT i (traceArgs q F R S Z A)) ≐
      coeffScale q F (entry A i)
        (coeffSum geomBody q F m (geomArgs q F R S (coeffPower q F R S Z i))) := by
  refine Prf.eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [_hh] using [subst_geomArgs,subst_coeffPower,subst_traceArgs,subst_entry]
  exact (scalar_right_congr _ _ _ (geom_at _ _ _ _ _ _)).eqTrans
    (column_at _ _ _ _ _ _ _ _).eqSymm

def traceRow : PTm 2 :=
  let h := fstT (var 1)
  let a := sndT (var 1)
  let x := fstT a
  let q := fstT (fstT x)
  let F := sndT (fstT x)
  let R := fstT (fstT (sndT x))
  let S := sndT (fstT (sndT x))
  let Z := sndT (sndT x)
  coeffScale q F (entry (sndT a) (var 0))
    (coeffPower q F R S (coeffPower q F R S Z h) (var 0))

theorem trace_row_at (q F R S Z A h i : PTm n) :
    Γ ⊢[PRAAx] inst2 traceRow i (pairT h (traceArgs q F R S Z A)) ≐
      coeffScale q F (entry A i) (coeffPower q F R S (coeffPower q F R S Z h) i) := by
  ipra_eval [traceRow,traceArgs,geomArgs,subst_coeffPower,subst_coeffScale,subst_entry]

theorem character_trace [ModularCoefficients] (q F R S Z A m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m) :
    Γ ⊢[PRAAx] doubleFold traceRow q F m m (traceArgs q F R S Z A) ≐
      coeffScale q F (entry A zero * m) (coeffUnit q F R S) := by
  have pos := le_trans Common.one_le_two hq
  refine (fold_exchange traceRow traceColumn q F m m _ (traceArgs q F R S Z A) pos ?_).eqTrans ?_
  · ipra_enter [_hh,_hi] with [hq,hF,hR] using [subst_traceArgs,pw]
    refine (trace_row_at _ _ _ _ _ _ _ _).eqTrans ?_
    exact (scalar_right_congr _ _ _ (coeff_power_swap _ _ _ _ _ _ _ hq hF hR)).eqTrans
      (column_at _ _ _ _ _ _ _ _).eqSymm
  refine (fold_single_slot (doubleFoldBody traceColumn) _ _ _ _ zero pos hm ?_).eqTrans ?_
  · ipra_enter [hi,ne] with [hq,hF,hR,hm,hz,pos] using
      [subst_doubleFoldData,subst_traceArgs,subst_separatedPowers,pw]
    refine (double_fold_at _ _ _ _ _ _).eqTrans ((column_sum _ _ _ _ _ _ _ _ pos).eqTrans ?_)
    refine (scalar_right_congr _ _ _ (character_sum_miss _ _ _ _ _ _ _ hq hF hR hm hz ?_)).eqTrans
      (scalar_zero_vec _ _ _)
    exact .impI (ne.wk.impE (Prf.eqTrans (Prf.eqSymm .hyp0)
      (rem_of_lt (Common.pos_of_one_le hm.wk) hi.wk)))
  refine (sum_congr _ _ (.eqRefl _) (double_fold_at _ _ _ _ _ _)).eqTrans ?_
  refine (empty_add_fold _ _ _ _ _ pos).eqTrans ((column_sum _ _ _ _ _ _ _ _ pos).eqTrans ?_)
  exact (scalar_right_congr _ _ _ (character_sum_hit _ _ _ _ _ _ _ hq hF hR hz.andE₁
    (rem_zero _))).eqTrans (scale_mul _ _ _ _ _ pos)

#print axioms trace_row_at
#print axioms character_trace

end LeanProofs.IPRA.Algebra.FiniteSeries

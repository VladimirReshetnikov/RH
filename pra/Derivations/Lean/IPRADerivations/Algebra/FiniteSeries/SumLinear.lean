import IPRADerivations.Algebra.FiniteSeries.SumExchange
import IPRADerivations.Algebra.FiniteSeries.Constants

/-! Termwise scalar and coefficient actions on finite sums of truncated series. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def scaledRows (f g : PTm 2) (q F N a t x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift a)
      (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))
omit [Coefficients] in
ipra_subst scaledRows [subst_jetScale,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem scale_slices (f g : PTm 2) (q F N a t x y i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (rows : Γ ⊢[PRAAx] scaledRows f g q F N a t x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffSum (jetSlice f) q F t (pairT i x)) ≐
      coeffSum (jetSlice g) q F t (pairT i y) := by
  refine fold_scale _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hj] with [hi] using [subst_pairT]
  refine (scalar_right_congr _ _ _ (jet_slice_at f _ _ _)).eqTrans ?_
  exact (jet_scale_at _ _ _ _ _ _ hi).eqSymm.eqTrans
    ((entry_congr (rows.allOpen.wk.impE hj) (.eqRefl _)).eqTrans (jet_slice_at g _ _ _).eqSymm)

theorem jet_sum_scale (f g : PTm 2) (q F N a t x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetScale (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift a)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetScale q F N a (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  change Γ ⊢[PRAAx] scaledRows f g q F N a t x y at rows
  apply sequence_congr_bounded jetScaleBody (jetSumBody g)
  ipra_enter [hi] with [hq,rows] using
    [subst_scaledRows,subst_jetScaleData,subst_jetSum,subst_jetSumData]
  refine (jet_scale_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_sum_body g _ _ _ _ _).eqSymm)
  exact (scalar_right_congr _ _ _ (jet_sum_at f _ _ _ _ _ _ hi)).eqTrans
    (scale_slices f g _ _ _ _ _ _ _ _ hq rows hi)

theorem jet_sum_act (f g : PTm 2) (q F R S N C t x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetAct (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N) (Syn.shift C)
        (inst2 f (var 0) (Syn.shift x)) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetAct q F R S N C (jetSum f q F N t x) ≐ jetSum g q F N t y := by
  refine (jet_const_mul _ _ _ _ _ _ _ hq).eqSymm.eqTrans
    (jet_sum_product _ _ _ _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_jetConst]
  exact (jet_const_mul _ _ _ _ _ _ _ hq).eqTrans (rows.allOpen.wk.impE hi)

/-- Assemble a rectangle from its row sums. -/
theorem nested_sum_of_rows (f g : PTm 2) (q F N m k x y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        jetSum g (Syn.shift q) (Syn.shift F) (Syn.shift N) (Syn.shift k) (pairT (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSum f q F N m x ≐ nestedSum g q F N m k y := by
  refine jet_sum_congr f (nestedBody g) _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_nestedData]
  exact (rows.allOpen.wk.impE hi).eqTrans (nested_at _ _ _ _ _ _ _).eqSymm

#print axioms jet_sum_scale
#print axioms jet_sum_act
#print axioms nested_sum_of_rows

end LeanProofs.IPRA.Algebra.FiniteSeries

import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCommonFibers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.FiniteInjectionInverse
import IPRADerivations.Foundations.FiniteLargestFiber

/-! # Grouping a signed sum in two stages

If the outer tag factors through a bounded class map, one may first
sum within classes. The test for the final label retains or discards
each whole class. The outer tags need no bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra
open LeanProofs.IPRA.Foundations.FiniteLargestFiber (classBody class_body_at)
open FiniteInjectionInverse (liftedBody lifted_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalFubini (row_body_at row_entry)
open RationalArithmetic (select_zero select_one subst_select)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalKernel (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c u t : PTm 2} {N K x i : PTm n}

def refinesGrouping (c u t : PTm 2) (N K x : PTm n) :=
  let k := inst2 c (var 0) (Syn.shift x)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ lt k (Syn.shift K) ⋏
    inst2 u (var 0) (Syn.shift x) ≐ inst2 t k (pairT (Syn.shift N) (Syn.shift x)))

ipra_subst refinesGrouping [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_pairT]

theorem refinesGrouping.atIndex (h : Γ ⊢[PRAAx] refinesGrouping c u t N K x)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 c i x) K ⋏ inst2 u i x ≐ inst2 t (inst2 c i x) (pairT N x) := by
  ipra_elim h at i with [hi] using [refinesGrouping,subst_inst2,subst_pairT]

private theorem lifted_group (c W : PTm 2) (k N j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (grouped (liftedBody c) (liftedBody W)) k (pairT N (pairT j x)) ≐
      inst2 (grouped c W) k (pairT N x) := by
  refine (grouped_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (grouped_at _ _ _ _ _).eqSymm)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_inst2,subst_pairT]
  rw [← row_body_at,← row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  rw [send_at,send_at]
  ipra_rw [lifted_at,lifted_at] using [subst_eqb,subst_select]

private theorem regroup_class (W : PTm 2) (j k : PTm n)
    (h : Γ ⊢[PRAAx] refinesGrouping c u t N K x) :
    Γ ⊢[PRAAx] inst2 (grouped (liftedBody c) (maskWeights (classBody u) (liftedBody W))) k
        (pairT N (pairT j x)) ≐ inst3 (sendTo t (grouped c W)) j k (pairT N x) := by
  have mask : Γ ⊢[PRAAx] fiberMask (liftedBody c) (classBody u) N (pairT j x) k
      (eqb (inst2 t k (pairT N x)) j) := by
    unfold fiberMask
    ipra_enter [hi,eq] with [h] using [subst_refinesGrouping,subst_inst2,subst_pairT,subst_eqb]
    ipra_rw [lifted_at] at eq
    exact (class_body_at _ _ _ _).eqTrans (Common.congrEqb
      ((refinesGrouping.atIndex h hi).andE₂.eqTrans (congrInst2 _ eq (.eqRefl _))) (.eqRefl _))
  rw [send_at]
  ipra_cases (eq_or_ne (inst2 t k (pairT N x)) j) as [hit,miss] with [mask]
  · ipra_rw [eqb_of_eq hit] at mask using [subst_fiberMask]
    exact ipra_chain [masked_group_one _ mask,lifted_group c W k N j x,
      ← select_one _ scalarZero _ (eqb_of_eq hit)]
  · ipra_rw [eqb_of_ne miss] at mask using [subst_fiberMask]
    exact (masked_group_zero _ mask).eqTrans (select_zero _ _ _ (eqb_of_ne miss)).eqSymm

theorem regroup (W : PTm 2) (j : PTm n) (h : Γ ⊢[PRAAx] refinesGrouping c u t N K x) :
    Γ ⊢[PRAAx] inst2 (grouped u W) j (pairT N x) ≐
      inst2 (grouped t (grouped c W)) j (pairT K (pairT N x)) := by
  have cover : Γ ⊢[PRAAx] covers (liftedBody c) N K (pairT j x) := by
    unfold covers
    ipra_enter [hi] with [h] using [subst_refinesGrouping,subst_inst2,subst_pairT]
    exact lt_congr (lifted_at _ _ _ _).eqSymm (.eqRefl _) (refinesGrouping.atIndex h hi).andE₁
  let V := maskWeights (classBody u) (liftedBody W)
  have read : Γ ⊢[PRAAx] inst2 (grouped u W) j (pairT N x) ≐ sum V N (pairT j x) := by
    unfold V
    refine (grouped_at _ _ _ _ _).eqTrans (sum_eq _ _ _ _ _ ?_)
    ipra_enter [_hi] using [subst_inst2,subst_pairT]
    rw [← row_body_at]
    refine (row_entry _ _ _ _).eqTrans ?_
    rw [send_at,maskWeights_at]
    ipra_rw [class_body_at,lifted_at] using [subst_select]
  refine read.eqTrans ((total V cover).eqSymm.eqTrans (Prf.eqTrans ?_ (grouped_at _ _ _ _ _).eqSymm))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hk] with [h] using [subst_refinesGrouping,subst_inst2,subst_pairT]
  rw [← row_body_at]
  exact (regroup_class W _ _ h).eqTrans (row_entry _ _ _ _).eqSymm

#print axioms refinesGrouping.atIndex
#print axioms regroup

end LeanProofs.IPRA.Analysis.RationalFiberSum

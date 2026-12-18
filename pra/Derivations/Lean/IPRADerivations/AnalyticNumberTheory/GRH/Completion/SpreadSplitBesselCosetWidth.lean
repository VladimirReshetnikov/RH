import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDensityDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCosetBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleOrder
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselCount

/-! # Exact integral width of the retained projector

The two upper group orders in the trace denominator cancel the same
factors in the size of a coset. Choosing the number of groups of four
to be a multiple of P now gives an explicit quotient of the width. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis.RationalNaturalScaling (dimension_of_density)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open ModularArithmetic.ColumnFrames (tupleOrder tuple_order subst_tupleOrder)
open SpreadDualVolume (dimension upper)
open SpreadSingular (field)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f C : PTm n}

def middleOrder (q p k f : PTm n) := tupleOrder q k f * tupleOrder p k f

ipra_subst middleOrder [subst_tupleOrder]

theorem coset_size (f : PTm n) (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hk : Γ ⊢[PRAAx] le one k) :
    let h := upper r k*f
    Γ ⊢[PRAAx] cosetSize q p r k f ≐ middleOrder q p k f * (pw q h*pw p h) := by
  refine (congrMul (Rows.size_eq f hq hk) (Rows.size_eq f hp hk)).eqTrans ?_
  unfold middleOrder
  ipra_rw [tuple_order f hq.andE₂.andE₂ hk,tuple_order f hp.andE₂.andE₂ hk]
  ipra_ring

theorem coset_width_exact (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)
    (hR : Γ ⊢[PRAAx] le (C*num 4) (cosetCount q p r k f)) :
    Γ ⊢[PRAAx] cosetWidth q p r k f C ≐ C * (num 4 * middleOrder q p k f * (pred q * pred p)) := by
  let h := upper r k*f
  have hd := Common.one_le_mul _ _ (pw_one_le (le_trans Common.one_le_two hq.andE₁) h)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) h)
  have hm : Γ ⊢[PRAAx] cosetSize q p r k f * (C*num 4) ≐
      (C*num 4*middleOrder q p k f) * (pw q h*pw p h) := by
    refine (congrMul (coset_size f hq hp hk) (.eqRefl _)).eqTrans ?_
    ipra_ring
  exact (dimension_of_density hd hm (coset_width hq hp hr hf hR)).eqTrans (by ipra_ring)

theorem coset_width_multiple (P : PTm n) (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le one k) (hf : Γ ⊢[PRAAx] le one f)
    (hR : Γ ⊢[PRAAx] le (P*quo (cosetCount q p r k f) (P*num 4)*num 4) (cosetCount q p r k f)) :
    let Q := quo (cosetCount q p r k f) (P*num 4)
    Γ ⊢[PRAAx] cosetWidth q p r k f (P*Q) ≐
      P * (Q * (num 4 * middleOrder q p k f * (pred q * pred p))) :=
  (coset_width_exact hq hp hr hk hf hR).eqTrans (mul_assoc _ _ _)

theorem middle_order_pos (f : PTm n) (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (middleOrder q p k f) :=
  Common.one_le_mul _ _
    (le_congr (.eqRefl _) (tuple_order f hq.andE₂.andE₂ hk) (Tuple.total_pos k f hq.andE₁))
    (le_congr (.eqRefl _) (tuple_order f hp.andE₂.andE₂ hk) (Tuple.total_pos k f hp.andE₁))

theorem coset_factor_pos (f : PTm n) (hq : Γ ⊢[PRAAx] field q (dimension r k))
    (hp : Γ ⊢[PRAAx] field p (dimension r k)) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le one (num 4 * middleOrder q p k f * (pred q * pred p)) := by
  have pos {a : PTm n} (h : Γ ⊢[PRAAx] le two a) : Γ ⊢[PRAAx] le one (pred a) :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_one_le (le_trans Common.one_le_two h)) h)
  exact Common.one_le_mul _ _
    (Common.one_le_mul (num 4) _ (by ipra_le!) (middle_order_pos f hq hp hk))
    (Common.one_le_mul _ _ (pos hq.andE₁) (pos hp.andE₁))

#print axioms coset_size
#print axioms coset_width_exact
#print axioms coset_width_multiple
#print axioms coset_factor_pos

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselGridAxis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseDifference

/-! # Reading one axis of the coset kernel at a pair of grid coordinates

After cancelling the common origin, the permutation reads the second
row inverse times the first. Both the middle comparison and the
zero-phase test are symmetric in the two rows. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank factorModulus factor_move permutation)
open RationalDivision (rationalEq_of_eq)
open SpreadClassMass (unit_hit unit_miss)
open SpreadDualVolume (dimension upper)
open SpreadSingular (field factor_field toGroup subst_toGroup)
open Rows (assemble assemble_spec assemble_relative assemble_phase phased tails phased_spec
  pureIndex rankPhase pure pure_of_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f i j u v x y a b : PTm n}

private theorem off_axis {g : PTm n} (e : Γ ⊢[PRAAx] field q (dimension r k))
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (miss : Γ ⊢[PRAAx] neg (pure q r k f g)) :
    Γ ⊢[PRAAx] fstT (rationalAt q r k f (toGroup q (dimension r k) f g)) ≐
      RationalGaussianEmbedding.scalarZero := by
  ipra_cases lt_or_le (Dilation.slot q r k f (Tuple.code q (dimension r k) f g))
    (pw q (upper r k*f)) as [hit,outside] with [e,hg,miss]
  · exact .botE _ (miss.impE (pure_of_slot e.andE₁ hit))
  exact (congrFst (rationalAt_miss e hg outside)).eqTrans RationalGaussianRealPart.real_zero

theorem rational_grid_axis (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total q k f))
    (hu : Γ ⊢[PRAAx] lt u (pw q (upper r k*f))) (hv : Γ ⊢[PRAAx] lt v (pw q (upper r k*f))) :
    let d := dimension r k
    let t := Tuple.move true q d f (assemble q r k f i u) (assemble q r k f j v)
    Γ ⊢[PRAAx] gridAxis q (fstT (rationalAt q r k f (toGroup q d f t))) i j
      (rankPhase q r k f (pureIndex q r k f u)) (rankPhase q r k f (pureIndex q r k f v)) := by
  intro d t
  have ht := Tuple.move_lt true e.andE₁ (assemble_spec e hk hi hu).andE₁.andE₁
    (assemble_spec e hk hj hv).andE₁.andE₁
  have rel := assemble_relative e hk hi hj hu hv
  refine .andI (.impI (rationalEq_of_eq (off_axis e.wk ht.wk ?_))) (.impI ?_)
  · exact .impI (Prf.hyp0.wk.impE (rel.andE₁.wk.wk.impE Prf.hyp0))
  · have same : (i ≐ j) :: Γ ⊢[PRAAx] i ≐ j := .hyp0
    have val := rationalAt_pure e.wk ht.wk (rel.andE₂.wk.impE same)
    exact rationalEq_of_eq (congrFst (val.eqTrans
      (phase_eq e.andE₁.wk (assemble_phase e.wk hk.wk hi.wk hu.wk hv.wk same))))

private theorem reverse_grid {a' b' g h : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (eg : Γ ⊢[PRAAx] g ≐ h)
    (ea : Γ ⊢[PRAAx] a' ≐ a) (eb : Γ ⊢[PRAAx] b' ≐ b)
    (test : Γ ⊢[PRAAx] gridAxis q (fstT (rationalAt q r k f (toGroup q (dimension r k) f h)))
      j i b' a') :
    Γ ⊢[PRAAx] gridAxis q (fstT (rationalAt q r k f (toGroup q (dimension r k) f g)))
      i j a b := by
  ipra_rw [eg,← ea,← eb] using [subst_gridAxis,subst_fstT,subst_rationalAt,subst_toGroup]
  have swap : Γ ⊢[PRAAx] SpreadClassMass.unitPhase q a' b' ≐ SpreadClassMass.unitPhase q b' a' := by
    ipra_cases eq_or_ne b' a' as [hit,miss] with [hq]
    · exact (unit_hit _ _ _ hq hit).eqTrans (unit_hit _ _ _ hq hit.eqSymm).eqSymm
    exact (unit_miss _ _ _ miss).eqTrans (unit_miss _ _ _
      (.impI (miss.wk.impE Prf.hyp0.eqSymm))).eqSymm
  refine .andI (.impI (test.andE₁.wk.impE ?_)) (.impI ?_)
  · exact .impI (Prf.hyp0.wk.impE Prf.hyp0.eqSymm)
  · ipra_rw [swap.wk] using [RationalArgmin.subst_rationalEq,subst_fstT]
    exact test.andE₂.wk.impE Prf.hyp0.eqSymm

theorem grid_axis (side : Bool)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (hx : Γ ⊢[PRAAx] lt x (Simultaneous.total q p (dimension r k) f))
    (hy : Γ ⊢[PRAAx] lt y (Simultaneous.total q p (dimension r k) f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total (factorModulus side q p) k f))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total (factorModulus side q p) k f))
    (hu : Γ ⊢[PRAAx] lt u (tails (factorModulus side q p) r k f))
    (hv : Γ ⊢[PRAAx] lt v (tails (factorModulus side q p) r k f))
    (ha : Γ ⊢[PRAAx] lt a (factorModulus side q p)) (hb : Γ ⊢[PRAAx] lt b (factorModulus side q p))
    (xread : Γ ⊢[PRAAx] factorRank side q p (dimension r k) f x ≐
      assemble (factorModulus side q p) r k f i (phased (factorModulus side q p) r k f u a))
    (yread : Γ ⊢[PRAAx] factorRank side q p (dimension r k) f y ≐
      assemble (factorModulus side q p) r k f j (phased (factorModulus side q p) r k f v b)) :
    let g := inst2 (permutation true) x (pairT y (Simultaneous.args q p (dimension r k) f))
    Γ ⊢[PRAAx] gridAxis (factorModulus side q p) (axisValue side true q p r k f zero g)
      i j a b := by
  intro g
  have e := factor_field side hq hp
  have h₁ := phased_spec e hr hf hu ha
  have h₂ := phased_spec e hr hf hv hb
  have move := (factor_move side true hq.andE₁ hp.andE₁ hy hx).eqTrans
    (Tuple.move_congr true _ _ _ yread xread)
  exact reverse_grid e.andE₁ move h₁.andE₂.andE₂ h₂.andE₂.andE₂
    (rational_grid_axis e hk hj hi h₂.andE₁ h₁.andE₁)

#print axioms rational_grid_axis
#print axioms grid_axis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

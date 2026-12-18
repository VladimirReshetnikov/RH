import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitPhaseCoordinate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentTransport
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentInverse
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleDifference

/-! # Detecting equal coordinates by one relative tuple

The middle rank determines whether a relative tuple is pure. In a
single middle fibre, its phase vanishes precisely when the two pure
parts have equal phases. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open SpreadDualVolume (dimension upper)
open SpreadSingular (field)
open ModularArithmetic (rem_add_cancel_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r k f g h i j u v : PTm n}

theorem relative_middle (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (a : Γ ⊢[PRAAx] accepted q r k f g) (b : Γ ⊢[PRAAx] accepted q r k f h) :
    let t := Tuple.move true q (dimension r k) f g h
    Γ ⊢[PRAAx] Fm.iff (pure q r k f t) (middleRank q r k f g ≐ middleRank q r k f h) := by
  intro t
  have hq := e.andE₁
  have ht := Tuple.move_lt true hq a.andE₁ b.andE₁
  have back : Γ ⊢[PRAAx] Tuple.move false q (dimension r k) f g t ≐ h :=
    Tuple.undo_move true hq a.andE₁ b.andE₁
  refine .andI (.impI ?_) (.impI ?_)
  · have z := middle_mul_pure hq.wk hk.wk a.wk ht.wk (Γ := pure q r k f t :: Γ) .hyp0
    ipra_rw [back.wk] at z using [subst_middle]
    unfold middleRank
    ipra_rw [z] using [Tuple.subst_index]
  · refine relative_pure e.wk hk.wk a.wk b.wk ?_
    refine (middle_read e.wk hk.wk a.wk).andE₂.eqSymm.eqTrans
      (Prf.eqTrans ?_ (middle_read e.wk hk.wk b.wk).andE₂)
    have same : (middleRank q r k f g ≐ middleRank q r k f h) :: Γ ⊢[PRAAx]
        middleRank q r k f g ≐ middleRank q r k f h := .hyp0
    ipra_rw [same] using [Tuple.subst_code]

theorem relative_zero (hq : Γ ⊢[PRAAx] le two q)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total q (dimension r k) f))
    (hh : Γ ⊢[PRAAx] lt h (Tuple.total q (dimension r k) f))
    (a : Γ ⊢[PRAAx] pure q r k f g) (b : Γ ⊢[PRAAx] pure q r k f h) :
    let t := Tuple.move true q (dimension r k) f g h
    Γ ⊢[PRAAx] Fm.iff (rankPhase q r k f t ≐ zero)
      (rankPhase q r k f h ≐ rankPhase q r k f g) := by
  intro t
  let x := rankPhase q r k f g
  let y := rankPhase q r k f h
  let z := rankPhase q r k f t
  have h₀ : Γ ⊢[PRAAx] rem (zero+x) q ≐ x :=
    (congrAp2 remF (zero_add x) (.eqRefl _)).eqTrans (Euler.rem_small hq (phase_lt hq hg a))
  have step : Γ ⊢[PRAAx] rem (z+x) q ≐ y :=
    (congrAp2 remF (add_comm z x) (.eqRefl _)).eqTrans (phase_relative hq hg hh a b)
  refine .andI (.impI (step.wk.eqSymm.eqTrans
    ((congrAp2 remF (congrAdd Prf.hyp0 (.eqRefl _)) (.eqRefl _)).eqTrans h₀.wk))) (.impI ?_)
  have hz := phase_lt hq (Tuple.move_lt true hq hg hh) (pure_relative hq hg hh a b)
  exact rem_add_cancel_right (Common.pos_of_two_le hq.wk) hz.wk
    (le_trans Common.one_le_two hq.wk) (step.wk.eqTrans (Prf.hyp0.eqTrans h₀.wk.eqSymm))

theorem assemble_relative (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total q k f))
    (hu : Γ ⊢[PRAAx] lt u (pw q (upper r k*f))) (hv : Γ ⊢[PRAAx] lt v (pw q (upper r k*f))) :
    let t := Tuple.move true q (dimension r k) f (assemble q r k f i u) (assemble q r k f j v)
    Γ ⊢[PRAAx] Fm.iff (pure q r k f t) (i ≐ j) := by
  have a := assemble_spec e hk hi hu
  have b := assemble_spec e hk hj hv
  have h := relative_middle e hk a.andE₁ b.andE₁
  have x := a.andE₂.andE₁
  have y := b.andE₂.andE₁
  exact .andI (.impI (x.wk.eqSymm.eqTrans ((h.andE₁.wk.impE Prf.hyp0).eqTrans y.wk)))
    (.impI (h.andE₂.wk.impE (x.wk.eqTrans (Prf.hyp0.eqTrans y.wk.eqSymm))))

theorem assemble_phase (e : Γ ⊢[PRAAx] field q (dimension r k)) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q k f))
    (hu : Γ ⊢[PRAAx] lt u (pw q (upper r k*f))) (hv : Γ ⊢[PRAAx] lt v (pw q (upper r k*f)))
    (same : Γ ⊢[PRAAx] i ≐ j) :
    let t := Tuple.move true q (dimension r k) f (assemble q r k f i u) (assemble q r k f j v)
    Γ ⊢[PRAAx] Fm.iff (rankPhase q r k f t ≐ zero)
      (rankPhase q r k f (pureIndex q r k f v) ≐ rankPhase q r k f (pureIndex q r k f u)) := by
  have a := pureIndex_spec e hu
  have b := pureIndex_spec e hv
  have l := lift_accepted r e.andE₁ hk hi
  have eq := Tuple.relative_left e.andE₁ l.andE₁ a.andE₁ b.andE₁
  have id : Γ ⊢[PRAAx] assemble q r k f j v ≐ assemble q r k f i v := by
    ipra_rw [same] using [subst_assemble]
  have z := rankPhase_congr q r k f ((Tuple.move_congr true _ _ _ (.eqRefl _) id).eqTrans eq)
  have h := relative_zero e.andE₁ a.andE₁ b.andE₁ a.andE₂.andE₁ b.andE₂.andE₁
  exact .andI (.impI (h.andE₁.wk.impE (z.wk.eqSymm.eqTrans Prf.hyp0)))
    (.impI (z.wk.eqTrans (h.andE₂.wk.impE Prf.hyp0)))

#print axioms relative_middle
#print axioms relative_zero
#print axioms assemble_relative
#print axioms assemble_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

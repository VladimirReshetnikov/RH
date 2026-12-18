import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwinerCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerPrograms

/-! # The initial kernel counts ordinary rectangular intertwiners

At stage zero the lower component is the empty sum. The initial
count is thus independent of the matrix X and of the generators. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (identifies_sum)
open LeanProofs.IPRA.Combinatorics.FrameMoments (height initialSize subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d S B b : PTm n}

theorem trial_zero (U T : PTm 2) (m d t S B w z X i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] inst2 (trial false upperLeft (lowerMap U T) upperRight) i
      (trials p m d t X zero (mapData p m d t S B w z)) ≐
    inst2 homTest (inst2 readTranspose i (shape p m d)) (homData p m d S B) := by
  have e := (lowerMap_at (Γ := Γ) U T p m d t S B w z zero i).eqTrans (lower_zero _ _ _ _ _ _ _ _ _)
  have a := upperLeft_at (Γ := Γ) p m d S B (pairT t (pairT w z)) zero i
  have c := upperRight_at (Γ := Γ) p m d S B (pairT t (pairT w z)) zero i
  have l := (add_eq p m d a ((mul_eq p m t d (.eqRefl X) e).eqTrans (mul_zero _ _ _ _ hp))).eqTrans
    (add_zero hp (mul_lt _ _ _ _ _ hp))
  exact (trial_test _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Common.congrEqb l c).eqTrans
    ((congrInst2 _ (readTranspose_at _ _ _ _) (.eqRefl _)).eqTrans (homTest_at _ _ _ _ _ _)).eqSymm)

theorem map_initial_count (U T : PTm 2) (m d t S B w z X : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] height (lifts upperLeft (lowerMap U T) upperRight) zero
      (liftData p m d t (pw p d) (mapData p m d t S B w z)) X ≐ homCount p m d S B := by
  have e := (congrMul (.eqRefl (size p m d)) (pw_zero (Γ := Γ) (pw p d))).eqTrans
    (Common.mul_one_right _)
  refine (kernel_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ((congrAp2 _ e (.eqRefl _)).eqTrans ?_)
  refine identifies_sum (.andI (transpose_permutation m d hp) ?_)
  ipra_enter [_hi] with [hp] using [subst_size,subst_shape,subst_trials,subst_inst2,subst_mapData,subst_homData]
  exact trial_zero _ _ _ _ _ _ _ _ _ _ _ hp

theorem map_initial (U T : PTm 2) (t w z : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] homCount p m d S B ≐ pw (pw p d) b) :
    Γ ⊢[PRAAx] initialSize (lifts upperLeft (lowerMap U T) upperRight) (size p m t) (pw p d) b
      (liftData p m d t (pw p d) (mapData p m d t S B w z)) := by
  unfold initialSize
  ipra_enter [_hx] with [hp,h] using [subst_height,subst_liftData,subst_mapData,subst_size,subst_homCount]
  exact h.eqSymm.eqTrans (map_initial_count _ _ _ _ _ _ _ _ _ _ hp).eqSymm

#print axioms map_initial

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

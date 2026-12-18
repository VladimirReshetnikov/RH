import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftCount
import IPRADerivations.Combinatorics.PermutationUpdate

/-! # Each perturbed lift count is one fiber of the correction map

Only the section condition R V = I and the size of the prescribed
target C are needed for each candidate. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.FiniteLargestFiber
  (count count_at classBody class_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m d t Q j y w Z i : PTm n} {V C R : PTm 2}

def sections (V C R : PTm 2) (p m d t Q j y w : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift p) (Syn.shift m) (Syn.shift d) * pw (Syn.shift Q) (Syn.shift j)) ⟶
    lt (inst2 C (var 0) (pairT (Syn.shift j) (Syn.shift y))) (size (Syn.shift p) (Syn.shift m) (Syn.shift d)) ⋏
    mul (Syn.shift p) (Syn.shift d) (Syn.shift t) (Syn.shift d)
      (inst2 R (Syn.shift j) (Syn.shift w)) (inst2 V (var 0) (pairT (Syn.shift j) (Syn.shift y))) ≐
      unit (Syn.shift p) (Syn.shift d))

ipra_subst sections [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_unit,subst_mul,subst_size]

theorem sections_at (h : Γ ⊢[PRAAx] sections V C R p m d t Q j y w)
    (hi : Γ ⊢[PRAAx] lt i (size p m d * pw Q j)) :
    Γ ⊢[PRAAx] lt (inst2 C i (pairT j y)) (size p m d) ⋏
      mul p d t d (inst2 R j w) (inst2 V i (pairT j y)) ≐ unit p d := by
  unfold sections at h
  ipra_elim h at i with [hi] using [subst_inst2,subst_unit,subst_mul,subst_size]

theorem trial_lt (A V C : PTm 2) (m d t X i y : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (inst2 (trial true A V C) i (dims p m d t (pairT X y))) (size p m d) :=
  lt_congr (trial_at true A V C p m d t X i y).eqSymm (.eqRefl _)
    (correction_lt m t d X (inst2 V i y) (inst2 A i y) (inst2 C i y) hp)

theorem trial_hit (A : PTm 2) (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] sections V C R p m d t Q j y w) (hz : Γ ⊢[PRAAx] lt Z (size p m d))
    (hi : Γ ⊢[PRAAx] lt i (size p m d * pw Q j)) :
    Γ ⊢[PRAAx] inst2 (trial false A V C) i
      (dims p m d t (pairT (perturb p m d t X Z (inst2 R j w)) (pairT j y))) ≐
      inst2 (classBody (trial true A V C)) i (pairT Z (dims p m d t (pairT X (pairT j y)))) := by
  have e := sections_at h hi
  refine (trial_at false A V C _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (class_body_at (trial true A V C) _ _ _).eqSymm)
  exact (correction_hit (inst2 A i (pairT j y)) X hp e.andE₁ hz e.andE₂).eqTrans
    (Common.congrEqb (trial_at true A V C p m d t X i (pairT j y)).eqSymm (.eqRefl Z))

theorem lift_fiber (A : PTm 2) (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] sections V C R p m d t Q j y w) (hz : Γ ⊢[PRAAx] lt Z (size p m d)) :
    Γ ⊢[PRAAx] inst2 (lifts A V C)
      (inst2 (move R false) X (pairT Z (pairT j (moveData p m d t w))))
      (pairT j (liftData p m d t Q y)) ≐
      count (trial true A V C) (size p m d * pw Q j) (dims p m d t (pairT X (pairT j y))) Z := by
  refine (congrInst2 _ (move_at _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    ((lifts_at _ _ _ _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (count_at _ _ _ _).eqSymm))
  refine sum_congr_bounded _ (classBody (trial true A V C)) _ _ _ ?_
  ipra_enter [hi] with [hp,h,hz] using [subst_sections,subst_dims,subst_size,subst_perturb,subst_inst2]
  exact trial_hit A _ hp h hz hi

#print axioms lift_fiber

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleDifference
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberInverse

/-! # Two-sided translations on tuple ranks

Applying the relative map twice gives a⁻¹ i b. Reversing each
relative map gives the inverse permutation on the retained indices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes right_of_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i j a b : PTm n}

def motion (p d f i a b : PTm n) := move true p d f (move true p d f i a) b

def motionArgs (p d f a b : PTm n) := pairT a (pairT b (args p d f))

def motionAt : PTm 2 :=
  let z := var 1
  let u := sndT (sndT z)
  motion (fstT u) (fstT (sndT u)) (sndT (sndT u)) (var 0) (fstT z) (fstT (sndT z))

private def back (p d f i a : PTm n) := move false p d f a (move true p d f i zero)

def undoMotion : PTm 2 :=
  let z := var 1
  let u := sndT (sndT z)
  let q := fstT u
  let e := fstT (sndT u)
  let k := sndT (sndT u)
  back q e k (back q e k (var 0) (fstT (sndT z))) (fstT z)

ipra_subst motion [subst_move]
ipra_subst motionArgs [subst_args]

theorem motion_at (p d f i a b : PTm n) :
    Γ ⊢[PRAAx] inst2 motionAt i (motionArgs p d f a b) ≐ motion p d f i a b := by
  ipra_eval [motionAt,motionArgs,args,subst_motion]

theorem motion_lt (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    Γ ⊢[PRAAx] lt (motion p d f i a b) (total p d f) :=
  move_lt true hp (move_lt true hp hi ha) hb

private theorem back_at (p d f i a b : PTm n) :
    Γ ⊢[PRAAx] inst2 undoMotion i (motionArgs p d f a b) ≐ back p d f (back p d f i b) a := by
  ipra_eval [undoMotion,motionArgs,args,back,subst_move]

private theorem back_relative (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (ha : Γ ⊢[PRAAx] lt a (total p d f)) :
    Γ ⊢[PRAAx] back p d f (move true p d f i a) a ≐ i := by
  have e := relative_left hp hi (move_lt true hp hi ha) (total_pos d f hp)
  have r := (move_congr true p d f (undo_move true hp hi ha) (move_units hp hi).andE₂).eqSymm.eqTrans e
  exact (move_congr false p d f (.eqRefl a) r.eqSymm).eqTrans (undo_move true hp ha hi)

private theorem motion_back (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (ha : Γ ⊢[PRAAx] lt a (total p d f))
    (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let z := motionArgs p d f a b
    Γ ⊢[PRAAx] inst2 undoMotion (inst2 motionAt i z) z ≐ i := by
  intro z
  refine (congrInst2 _ (motion_at _ _ _ _ _ _) (.eqRefl z)).eqTrans ((back_at _ _ _ _ _ _).eqTrans ?_)
  have e := back_relative hp (move_lt true hp hi ha) hb
  exact (move_congr false p d f (.eqRefl a) (move_congr true p d f e (.eqRefl zero))).eqTrans
    (back_relative hp hi ha)

theorem permutes_motion (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    Γ ⊢[PRAAx] permutes motionAt undoMotion (total p d f) (motionArgs p d f a b) := by
  have range : Γ ⊢[PRAAx] boundedRange motionAt (total p d f) (motionArgs p d f a b) := by
    unfold boundedRange
    ipra_enter [hi] with [hp,ha,hb] using [subst_total,subst_motionArgs,subst_inst2]
    exact lt_congr (motion_at _ _ _ _ _ _).eqSymm (.eqRefl _) (motion_lt hp hi ha hb)
  have left : Γ ⊢[PRAAx] inverseLaw motionAt undoMotion (total p d f) (motionArgs p d f a b) := by
    unfold inverseLaw
    ipra_enter [hi] with [hp,ha,hb] using [subst_total,subst_motionArgs,subst_inst2]
    exact motion_back hp hi ha hb
  refine .andI range (.andI ?_ (.andI left ?_))
  · unfold boundedRange
    ipra_enter [hi] with [range,left] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
    exact (right_of_left range left hi).andE₁
  · unfold inverseLaw
    ipra_enter [hi] with [range,left] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
    exact (right_of_left range left hi).andE₂

#print axioms motion_lt
#print axioms permutes_motion

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple

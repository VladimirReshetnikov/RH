import IPRADerivations.Combinatorics.WeightedTests.MatrixCodeFilter
import IPRADerivations.Combinatorics.WeightedTests.MatrixRegularAction

/-! # Read two slot actions from one simultaneous matrix table

Both programs query the same code at the same index and use the
same tuple parameters. Each then extracts its own matrix and reads
a row in the radix of the corresponding vector space. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

open_ipra
open ResiduePivot hiding subst_args
open ResiduePivot.Coded (act subst_act act_at act_lt identity_act)
open ResiduePivot.Coded.Simultaneous (args subst_args left right subst_left subst_right
  origin subst_origin read_join)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R : PTm 2} {q p d f g j v : PTm n}

private def codeAt (R : PTm 2) (g z : PTm n) := inst2 R g z
ipra_subst codeAt [subst_inst2]

private def projectRows (first : Bool) (R : PTm 2) : PTm 2 :=
  let w := sndT (sndT (var 1))
  let m := fstT w
  let d := fstT (sndT w)
  let z := sndT (sndT w)
  let p := sndT (fstT z)
  let f := sndT (sndT z)
  let a := codeAt R (fstT (var 1)) z
  let b := if first then left p d f a else right p d f a
  let j := fstT (sndT (var 1))
  digit (pw m d) (Coded.Tuple.get m d b j) (var 0)

def firstRows (R : PTm 2) := projectRows true R
def secondRows (R : PTm 2) := projectRows false R

theorem firstRows_at (R : PTm 2) (q p d f g j i : PTm n) :
    let z := args q p d f
    Γ ⊢[PRAAx] inst2 (firstRows R) i (atRow g j (space q d z)) ≐
      digit (pw q d) (Coded.Tuple.get q d (left p d f (inst2 R g z)) j) i := by
  intro z
  unfold z
  ipra_eval [firstRows,projectRows,atRow,space,args,subst_digit,pw,
    Coded.Tuple.subst_get,subst_left,subst_codeAt]

theorem secondRows_at (R : PTm 2) (q p d f g j i : PTm n) :
    let z := args q p d f
    Γ ⊢[PRAAx] inst2 (secondRows R) i (atRow g j (space p d z)) ≐
      digit (pw p d) (Coded.Tuple.get p d (right p d f (inst2 R g z)) j) i := by
  intro z
  unfold z
  ipra_eval [secondRows,projectRows,atRow,space,args,subst_digit,pw,
    Coded.Tuple.subst_get,subst_right,subst_codeAt]

theorem firstRows_value (R : PTm 2) (p d f g j v : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let z := args q p d f
    Γ ⊢[PRAAx] valAt (firstRows R) q d g j (space q d z) v ≐
      act q d (Coded.Tuple.get q d (left p d f (inst2 R g z)) j) v := by
  intro z
  unfold z
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (act_lt _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_valAt,subst_space,subst_args,
    subst_act,Coded.Tuple.subst_get,subst_left,subst_inst2]
  refine (matVec_at _ _ _ hq hi).eqTrans (Prf.eqTrans ?_ (act_at _ _ hq hi).eqSymm)
  ipra_rw [firstRows_at] using [subst_dot,rem]

theorem secondRows_value (R : PTm 2) (q d f g j v : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    let z := args q p d f
    Γ ⊢[PRAAx] valAt (secondRows R) p d g j (space p d z) v ≐
      act p d (Coded.Tuple.get p d (right p d f (inst2 R g z)) j) v := by
  intro z
  unfold z
  refine digit_ext hp (matVec_lt _ _ _ _ hp) (act_lt _ _ _ hp) ?_
  ipra_enter [hi] with [hp] using [subst_digit,subst_valAt,subst_space,subst_args,
    subst_act,Coded.Tuple.subst_get,subst_right,subst_inst2]
  refine (matVec_at _ _ _ hp hi).eqTrans (Prf.eqTrans ?_ (act_at _ _ hp hi).eqSymm)
  ipra_rw [secondRows_at] using [subst_dot,rem]

private theorem read_origin (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] inst2 R zero (args q p d f) ≐ origin q p d f) :
    let a := inst2 R zero (args q p d f)
    Γ ⊢[PRAAx] (left p d f a ≐ Coded.Tuple.origin q d f) ⋏
      (right p d f a ≐ Coded.Tuple.origin p d f) := by
  ipra_rw [e] using [subst_left,subst_right]
  exact read_join _ (le_trans Common.one_le_two hp) (Coded.Tuple.origin_valid d f hp).andE₁

theorem firstRows_neutral (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] inst2 R zero (args q p d f) ≐ origin q p d f) :
    Γ ⊢[PRAAx] neutral (firstRows R) q d f (space q d (args q p d f)) := by
  unfold neutral neutralAt
  ipra_enter [hj,hv] with [hq,hp,e] using [subst_valAt,subst_space,subst_args,
    subst_origin,subst_inst2,pw]
  refine (firstRows_value _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  ipra_rw [(read_origin hp e).andE₁,Coded.Tuple.origin_get _ hq hj] using
    [subst_act,Coded.Tuple.subst_get,subst_left]
  exact identity_act hq hv

theorem secondRows_neutral (_hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] inst2 R zero (args q p d f) ≐ origin q p d f) :
    Γ ⊢[PRAAx] neutral (secondRows R) p d f (space p d (args q p d f)) := by
  unfold neutral neutralAt
  ipra_enter [hj,hv] with [hp,e] using [subst_valAt,subst_space,subst_args,
    subst_origin,subst_inst2,pw]
  refine (secondRows_value _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans ?_
  ipra_rw [(read_origin hp e).andE₂,Coded.Tuple.origin_get _ hp hj] using
    [subst_act,Coded.Tuple.subst_get,subst_right]
  exact identity_act hp hv

#print axioms firstRows_value
#print axioms secondRows_value
#print axioms firstRows_neutral
#print axioms secondRows_neutral

end LeanProofs.IPRA.Combinatorics.WeightedTests.Slots

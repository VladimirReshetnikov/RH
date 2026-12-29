import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorMotion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation
import IPRADerivations.Core.InductTactics

/-! # Two-sided stability of the span of a class function

The relative map i ↦ i⁻¹ a takes the table of translates to its
transpose. Applying relative maps twice preserves the table, and
therefore also preserves the projector onto its columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args permutation permutation_at move subst_move move_lt move_congr
   move_assoc undo_move relative_left motion subst_motion motion_lt motionAt motionArgs
   subst_motionArgs motion_at permutes_motion)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (commutes_selected)
open RationalPermutationMatrix (invariantRect invariantRectRow invariant_of_commutes
  invariant_at intertwines transpose_intertwines)
open RationalTensorPower (stable stableColumns stableRow stablePair stableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d f i j a b x : PTm n} {c : PTm 2}

def rotates (c : PTm 2) (p d f x : PTm n) :=
  let q := Syn.shift (Syn.shift p)
  let r := Syn.shift (Syn.shift d)
  let k := Syn.shift (Syn.shift f)
  let v := Syn.shift (Syn.shift x)
  Fm.all (Fm.all (lt (var 1) (total q r k) ⟶ lt (var 0) (total q r k) ⟶
    inst2 c (move false q r k (var 1) (var 0)) v ≐ inst2 c (move false q r k (var 0) (var 1)) v))

ipra_subst rotates [Syn.shift_subst,Syn.subst_shift,subst_total,subst_inst2,subst_move]

theorem rotates_at (h : Γ ⊢[PRAAx] rotates c p d f x)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f)) :
    Γ ⊢[PRAAx] inst2 c (move false p d f i j) x ≐ inst2 c (move false p d f j i) x := by
  ipra_elims h at [i,j] with [hi,hj] using [rotates,subst_total,subst_inst2,subst_move]

private theorem chain (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (total p d f))
    (hj : Γ ⊢[PRAAx] lt j (total p d f)) (ha : Γ ⊢[PRAAx] lt a (total p d f)) :
    Γ ⊢[PRAAx] move false p d f (move true p d f i j) (move true p d f j a) ≐ move true p d f i a := by
  have h := move_lt true hp hi hj
  have k := move_lt true hp hj ha
  have e := (move_assoc hp hi h k).eqSymm.eqTrans
    ((move_congr false p d f (undo_move true hp hi hj) (.eqRefl _)).eqTrans (undo_move true hp hj ha))
  exact (undo_move false hp hi (move_lt false hp h k)).eqSymm.eqTrans
    (move_congr true p d f (.eqRefl i) e)

theorem relative_transpose (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] rotates c p d f x)
    (hi : Γ ⊢[PRAAx] lt i (total p d f)) (hj : Γ ⊢[PRAAx] lt j (total p d f))
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) :
    let rel := fun v w => move true p d f v w
    Γ ⊢[PRAAx] inst2 c (rel (rel i a) (rel j a)) x ≐ inst2 c (rel j i) x := by
  have t := move_lt true hp ha hi
  have u := move_lt true hp hj ha
  have e := (move_congr false p d f (.eqRefl (move true p d f a i))
    (undo_move false hp hi u).eqSymm).eqTrans (chain hp ha hi (move_lt false hp hi u))
  have z := (relative_left hp hi (move_lt true hp hi ha) u).eqSymm.eqTrans
    (move_congr true p d f (undo_move true hp hi ha) (.eqRefl _))
  refine (congrInst2 c (z.eqTrans e.eqSymm) (.eqRefl _)).eqTrans ?_
  exact (rotates_at h t u).eqTrans (congrInst2 _ (chain hp hj ha hi) (.eqRefl _))

theorem tuple_motion (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] rotates c p d f x)
    (ha : Γ ⊢[PRAAx] lt a (total p d f)) (hb : Γ ⊢[PRAAx] lt b (total p d f)) :
    let m := total p d f
    let u := motionArgs p d f a b
    Γ ⊢[PRAAx] invariantRect motionAt motionAt (tupleTable c p d f x) m m u u := by
  dsimp only [invariantRect,invariantRectRow]
  ipra_enter [hi,hj] with [hp,h,ha,hb] using [subst_total,subst_motionArgs,subst_inst2,subst_rotates,
    subst_tupleTable,subst_cell,subst_rationalEq]
  ipra_rw* [motion_at] using [subst_cell,subst_rationalEq]
  apply rationalEq_of_eq
  refine (translates_at _ _ _ _ (motion_lt hp hi ha hb) (motion_lt hp hj ha hb)).eqTrans ?_
  refine Prf.eqTrans ?_ (translates_at _ _ _ _ hi hj).eqSymm
  ipra_rw* [permutation_at] using [subst_inst2]
  exact (relative_transpose hp h (move_lt true hp hi ha) (move_lt true hp hj ha) hb).eqTrans
    (relative_transpose hp h hj hi ha)

theorem stable_part (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] rotates c p d f x) :
    Γ ⊢[PRAAx] stable (part c p d f x) p d f := by
  simp only [stable,stableColumns,stableRow,stablePair,stableAt,SumTactics.inst2_var0]
  ipra_enter [hi,hj,ha,hb] with [hp,h] using [subst_rotates,subst_total,subst_part,subst_cell,
    subst_motion,subst_rationalEq,subst_inst2]
  have a := permutes_motion hp ha hb
  have k := tuple_motion hp h ha hb
  have inv := invariant_of_commutes a (commutes_selected (intertwines a a k) (transpose_intertwines a a k))
  have e := invariant_at inv hi hj
  ipra_rw* [motion_at] at e using [subst_cell,subst_rationalEq]
  exact e

#print axioms relative_transpose
#print axioms tuple_motion
#print axioms stable_part

end LeanProofs.IPRA.Analysis.RationalTranslatedRank

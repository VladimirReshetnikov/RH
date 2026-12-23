import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameImageIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockKrylovPrefix

/-! # Growing an invariant frame while keeping the prescribed prefix

At each step select the first intertwiner outside the current image.
Only the new blocks are stored by recursion. Horizontal concatenation
with the original frame makes recovery of its columns immediate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d k T B X : PTm n}

def outsideBlock (p t d k T B X : PTm n) :=
  sel outsideTest zero (size p t d) (choiceData p t d k T B X)

ipra_subst outsideBlock [subst_sel,subst_size,subst_choiceData]

theorem outsideBlock_spec
    (a : Γ ⊢[PRAAx] le one (outsideCount p t d T B (frameResidual p t (d*k) X))) :
    let V := outsideBlock p t d k T B X
    Γ ⊢[PRAAx] lt V (size p t d) ⋏ neg (inst2 outsideTest V (choiceData p t d k T B X) ≐ zero) := by
  have v := sel_spec outsideTest (r := zero) a
  exact .andI v.andE₁ v.andE₂.andE₁

private def tailStep : PTm 3 :=
  let a := fstT (var 2)
  let u := fstT a
  let p := fstT (fstT u)
  let t := sndT (fstT u)
  let d := fstT (sndT u)
  let k := sndT (sndT u)
  let X := horizontal p t (d*k) (sndT (var 2)) (var 1)
  let V := outsideBlock p t d (k+var 0) (fstT (sndT a)) (sndT (sndT a)) X
  horizontal p t (d*var 0) (var 1) V

def frameTail (p t d k T B X i : PTm n) :=
  ap2 (rec2 zero tailStep) i (pairT (data p t d k T B) X)

def grow (p t d k T B X i : PTm n) :=
  horizontal p t (d*k) X (frameTail p t d k T B X i)

ipra_subst frameTail [subst_data]
ipra_subst grow [subst_horizontal,subst_frameTail]

theorem grow_zero (p t d k T B X : PTm n) :
    Γ ⊢[PRAAx] grow p t d k T B X zero ≐ X := by
  have e : Γ ⊢[PRAAx] frameTail p t d k T B X zero ≐ zero := by
    ipra_eval [frameTail,subst_data]
  exact (congrAdd (.eqRefl X) (mul_eq_zero_of_left e)).eqTrans (IPRA.add_zero _)

private theorem tail_succ (p t d k T B X i : PTm n) :
    Γ ⊢[PRAAx] frameTail p t d k T B X (succ i) ≐
      horizontal p t (d*i) (frameTail p t d k T B X i)
        (outsideBlock p t d (k+i) T B (grow p t d k T B X i)) := by
  unfold grow frameTail data
  refine (rec2_succ _ _ _ _).eqTrans ?_
  ipra_eval [tailStep,subst_horizontal,subst_outsideBlock]

theorem grow_succ (p t d k T B X i : PTm n) :
    let Y := grow p t d k T B X i
    Γ ⊢[PRAAx] grow p t d k T B X (succ i) ≐
      horizontal p t (d*(k+i)) Y (outsideBlock p t d (k+i) T B Y) :=
  (horizontal_eq _ _ _ (.eqRefl X) (tail_succ _ _ _ _ _ _ _ _)).eqTrans
    (horizontal_assoc _ _ _ _ _ ((IPRA.mul_add d k i).eqTrans (IPRA.add_comm _ _)))

theorem grow_first (T B i : PTm n) {N : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d*k+d*i) (hx : Γ ⊢[PRAAx] lt X (size p t (d*k))) :
    Γ ⊢[PRAAx] mul p t N (d*k) (grow p t d k T B X i) (headIn p (d*k) (d*i)) ≐ X :=
  horizontal_first _ hp hn hx

#print axioms outsideBlock_spec
#print axioms grow_zero
#print axioms grow_succ
#print axioms grow_first

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

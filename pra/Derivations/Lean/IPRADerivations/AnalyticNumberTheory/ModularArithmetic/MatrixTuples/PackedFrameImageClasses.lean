import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameImages
import IPRADerivations.Combinatorics.UniformClasses

/-! # Numbering the images of invariant frames

In the filtered list of frames, keep the least index for each image.
Right multiplication by the invertible intertwiners on the source lists
the frames above any one image. The coordinates of a frame in the chosen
basis give the inverse enumeration.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open LeanProofs.IPRA.Foundations
open FilteredEnumeration (rank sel sel_spec rank_lt_size sel_rank)
open FilteredEnumerationCode (subst_sel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d k T B M V i j r a : PTm n}

def item (p t d k T B i : PTm n) :=
  sel frameBody i (size p t (d*k)) (frameData p t d k T B)

def position (p t d k T B M : PTm n) :=
  rank frameBody M (frameData p t d k T B)

ipra_subst item [subst_sel,subst_size,subst_frameData]
ipra_subst position [rank,subst_frameData]

theorem item_spec (hi : Γ ⊢[PRAAx] lt i (frameCount p t d k T B)) :
    let M := item p t d k T B i
    Γ ⊢[PRAAx] member p t d k T B M ⋏ position p t d k T B M ≐ i := by
  have u := sel_spec frameBody hi
  exact .andI (.andI u.andE₁ u.andE₂.andE₁) u.andE₂.andE₂

theorem position_spec (m : Γ ⊢[PRAAx] member p t d k T B M) :
    let i := position p t d k T B M
    Γ ⊢[PRAAx] lt i (frameCount p t d k T B) ⋏ item p t d k T B i ≐ M :=
  .andI (rank_lt_size frameBody m.andE₁ m.andE₂) (sel_rank frameBody m.andE₁ m.andE₂)

theorem position_eq (p t d k T B : PTm n) (e : Γ ⊢[PRAAx] M ≐ V) :
    Γ ⊢[PRAAx] position p t d k T B M ≐ position p t d k T B V :=
  congrAp2 _ e (.eqRefl _)

def data (p t d k T B : PTm n) := pairT (pairT (pairT p t) (pairT d k)) (pairT T B)

ipra_subst data

private def program (op : PTm 3 → PTm 3 → PTm 3 → PTm 3 → PTm 3 → PTm 3 → PTm 3 → PTm 3 → PTm 3) :
    PTm 3 :=
  let u := fstT (var 2)
  op (fstT (fstT u)) (sndT (fstT u)) (fstT (sndT u)) (sndT (sndT u))
    (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def relation := program fun p t d k T B i r =>
  test p t (d*k) (item p t d k T B r) (item p t d k T B i)

def place := program fun p t d k T B a r =>
  position p t d k T B (mul p t (d*k) (d*k) (item p t d k T B r)
    (item p (d*k) d k (copies p d k B) B a))

def slot := program fun p t d k T B i r =>
  position p (d*k) d k (copies p d k B) B
    (coordinates p t (d*k) (item p t d k T B r) (item p t d k T B i))

def count (p t d k T B : PTm n) :=
  BoundedClasses.size relation (frameCount p t d k T B) (data p t d k T B)

ipra_subst count [BoundedClasses.subst_size,subst_frameCount,subst_data]

theorem relation_at (p t d k T B i r : PTm n) :
    Γ ⊢[PRAAx] inst3 relation i r (data p t d k T B) ≐
      test p t (d*k) (item p t d k T B r) (item p t d k T B i) := by
  ipra_eval [relation,program,data,subst_test,subst_item]

theorem place_at (p t d k T B a r : PTm n) :
    Γ ⊢[PRAAx] inst3 place a r (data p t d k T B) ≐
      position p t d k T B (mul p t (d*k) (d*k) (item p t d k T B r)
        (item p (d*k) d k (copies p d k B) B a)) := by
  ipra_eval [place,program,data,subst_position,subst_mul,subst_item,subst_copies]

theorem slot_at (p t d k T B i r : PTm n) :
    Γ ⊢[PRAAx] inst3 slot i r (data p t d k T B) ≐
      position p (d*k) d k (copies p d k B) B
        (coordinates p t (d*k) (item p t d k T B r) (item p t d k T B i)) := by
  ipra_eval [slot,program,data,subst_position,subst_coordinates,subst_item,subst_copies]

theorem join (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (frameCount p t d k T B))
    (hj : Γ ⊢[PRAAx] lt j (frameCount p t d k T B)) (hr : Γ ⊢[PRAAx] lt r (frameCount p t d k T B))
    (a : Γ ⊢[PRAAx] inst3 relation i r (data p t d k T B) ≐ zero)
    (b : Γ ⊢[PRAAx] inst3 relation j r (data p t d k T B) ≐ zero) :
    Γ ⊢[PRAAx] inst3 relation i j (data p t d k T B) ≐ zero := by
  have m := (item_spec hr).andE₁
  have x := (item_spec hi).andE₁
  have y := (item_spec hj).andE₁
  have sy := (of_frameBody y.andE₂).andE₂
  ipra_rw [relation_at] at a
  ipra_rw [relation_at] at b
  exact (relation_at _ _ _ _ _ _ _ _).eqTrans (test_trans hp y.andE₁ sy m.andE₁ x.andE₁
    (test_symm hp m.andE₁ y.andE₁ sy b) a)

theorem laws (t d k T B : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] BoundedClasses.laws relation (frameCount p t d k T B) (data p t d k T B) := by
  unfold BoundedClasses.laws BoundedClasses.row BoundedClasses.common
  ipra_enter [hi] with [hp] using [subst_frameCount,subst_data,subst_inst3]
  have m := (item_spec hi).andE₁
  refine .andI ((relation_at _ _ _ _ _ _ _ _).eqTrans
    (test_self hp m.andE₁ (of_frameBody m.andE₂).andE₂)) ?_
  ipra_enter [hj,hr,a,b] with [hp,hi] using [subst_frameCount,subst_data,subst_inst3]
  exact join hp hi hj hr a b

theorem outward (hp : Γ ⊢[PRAAx] le two p) (hr : Γ ⊢[PRAAx] lt r (frameCount p t d k T B))
    (ha : Γ ⊢[PRAAx] lt a (frameCount p (d*k) d k (copies p d k B) B)) :
    let z := data p t d k T B
    let i := inst3 place a r z
    Γ ⊢[PRAAx] lt i (frameCount p t d k T B) ⋏ inst3 relation i r z ≐ zero ⋏ inst3 slot i r z ≐ a := by
  dsimp only
  have m := (item_spec hr).andE₁
  have u := item_spec ha
  have s := (of_frameBody m.andE₂).andE₂
  have b := position_spec (compose hp m u.andE₁)
  ipra_rw [place_at] using [subst_inst3]
  refine .andI b.andE₁ (.andI ?_ ?_)
  · ipra_rw [relation_at,b.andE₂] using [subst_test]
    exact test_of_factor hp m.andE₁ s (.eqRefl _)
  ipra_rw [slot_at,b.andE₂] using [subst_position,subst_coordinates]
  exact (position_eq _ _ _ _ _ _
    (frame_recovers hp (frameInverse_spec s).andE₂ u.andE₁.andE₁)).eqTrans u.andE₂

theorem inward (hp : Γ ⊢[PRAAx] le two p) (hr : Γ ⊢[PRAAx] lt r (frameCount p t d k T B))
    (hi : Γ ⊢[PRAAx] lt i (frameCount p t d k T B))
    (e : Γ ⊢[PRAAx] inst3 relation i r (data p t d k T B) ≐ zero) :
    let z := data p t d k T B
    let a := inst3 slot i r z
    Γ ⊢[PRAAx] lt a (frameCount p (d*k) d k (copies p d k B) B) ⋏ inst3 place a r z ≐ i := by
  dsimp only
  have m := (item_spec hr).andE₁
  have v := item_spec hi
  ipra_rw [relation_at] at e
  have b := position_spec (coordinate_frame hp m v.andE₁ e)
  ipra_rw [slot_at] using [subst_inst3]
  refine .andI b.andE₁ ?_
  ipra_rw [place_at,b.andE₂] using [subst_position,subst_mul]
  exact (position_eq _ _ _ _ _ _ (factor hp v.andE₁.andE₁ e)).eqTrans v.andE₂

theorem uniform (t d k T B : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] BoundedClasses.uniform relation place slot (frameCount p t d k T B)
      (frameCount p (d*k) d k (copies p d k B) B) (data p t d k T B) := by
  refine .andI (laws _ _ _ _ _ hp) ?_
  dsimp only [BoundedClasses.outward,BoundedClasses.inward]
  ipra_enter [hr] with [hp] using [subst_frameCount,subst_data,subst_copies,subst_inst3]
  refine .andI ?_ ?_
  · ipra_enter [ha] with [hp,hr] using [subst_frameCount,subst_data,subst_copies,subst_inst3]
    exact outward hp hr ha
  ipra_enter [hi,e] with [hp,hr] using [subst_frameCount,subst_data,subst_copies,subst_inst3]
  exact inward hp hr hi e

theorem count_mul (t d k T B : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] frameCount p t d k T B ≐
      frameCount p (d*k) d k (copies p d k B) B * count p t d k T B :=
  BoundedClasses.size_mul (uniform t d k T B hp)

#print axioms laws
#print axioms uniform
#print axioms count_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

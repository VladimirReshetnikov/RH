import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameImageClasses

/-! # Accessing the distinct images by index

An index selects one actual invariant frame. Two frames have the same
index precisely when the image test succeeds.
-/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d k T B M V j : PTm n}

def index (p t d k T B M : PTm n) :=
  BoundedClasses.index relation (frameCount p t d k T B) (data p t d k T B) (position p t d k T B M)

def representative (p t d k T B j : PTm n) :=
  item p t d k T B (BoundedClasses.rep relation (frameCount p t d k T B) (data p t d k T B) j)

ipra_subst index [BoundedClasses.subst_index,subst_frameCount,subst_data,subst_position]
ipra_subst representative [subst_item,BoundedClasses.subst_rep,subst_frameCount,subst_data]

theorem representative_spec (hj : Γ ⊢[PRAAx] lt j (count p t d k T B)) :
    let M := representative p t d k T B j
    Γ ⊢[PRAAx] member p t d k T B M ⋏ index p t d k T B M ≐ j := by
  have r := BoundedClasses.rep_spec hj
  have u := item_spec r.andE₁
  refine .andI u.andE₁ ?_
  unfold index representative
  ipra_rw [u.andE₂] using [BoundedClasses.subst_index]
  exact r.andE₂

theorem index_spec (hp : Γ ⊢[PRAAx] le two p) (m : Γ ⊢[PRAAx] member p t d k T B M) :
    let j := index p t d k T B M
    Γ ⊢[PRAAx] lt j (count p t d k T B) ⋏
      test p t (d*k) (representative p t d k T B j) M ≐ zero := by
  have h := laws t d k T B hp
  have r := position_spec m
  have v := BoundedClasses.related_rep h r.andE₁
  ipra_rw [relation_at,r.andE₂] at v using [subst_test]
  exact .andI (BoundedClasses.index_spec h r.andE₁).andE₂ v

theorem index_eq_iff (hp : Γ ⊢[PRAAx] le two p)
    (m : Γ ⊢[PRAAx] member p t d k T B M) (v : Γ ⊢[PRAAx] member p t d k T B V) :
    Γ ⊢[PRAAx] Fm.iff (index p t d k T B M ≐ index p t d k T B V) (test p t (d*k) M V ≐ zero) := by
  have h := laws t d k T B hp
  have a := position_spec m
  have b := position_spec v
  have e : Γ ⊢[PRAAx] inst3 relation (position p t d k T B V) (position p t d k T B M)
      (data p t d k T B) ≐ test p t (d*k) M V := by
    ipra_rw [relation_at,a.andE₂,b.andE₂] using [subst_test]
  exact .andI (.impI (e.wk.eqSymm.eqTrans
    (BoundedClasses.related_of_index h.wk b.andE₁.wk a.andE₁.wk Prf.hyp0.eqSymm)))
    (.impI (BoundedClasses.index_eq h.wk b.andE₁.wk a.andE₁.wk (e.wk.eqTrans Prf.hyp0)).eqSymm)

#print axioms representative_spec
#print axioms index_spec
#print axioms index_eq_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

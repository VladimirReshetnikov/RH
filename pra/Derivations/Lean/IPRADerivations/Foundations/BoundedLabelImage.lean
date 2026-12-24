import IPRADerivations.Foundations.BoundedClassOrigin
import IPRADerivations.Foundations.BoundedLabelPairs

/-! # Indexing the image of two label programs

The class index identifies equal output pairs even when a pair occurs
on many rows. Reading the representative preserves both outputs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N i j : PTm n}

theorem joint_size_pos (F G : PTm 2) (y : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (size (joint F G) N y) :=
  size_pos (joint_laws F G N y) hn

theorem joint_index_iff (F G : PTm 2) (y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] Fm.iff (index (joint F G) N y i ≐ index (joint F G) N y j)
      ((inst2 F i y ≐ inst2 F j y) ⋏ (inst2 G i y ≐ inst2 G j y)) := by
  have h := joint_laws (Γ := Γ) F G N y
  refine .iffI (.impI ?_) (.impI ?_)
  · exact joint_eq (related_of_index h.wk hi.wk hj.wk .hyp0)
  · exact index_eq h.wk hi.wk hj.wk (joint_of_eq Prf.hyp0.andE₁ Prf.hyp0.andE₂)

theorem joint_row (F G : PTm 2) (y : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    let k := index (joint F G) N y i
    let a := rep (joint F G) N y k
    Γ ⊢[PRAAx] lt k (size (joint F G) N y) ⋏
      (inst2 F i y ≐ inst2 F a y) ⋏ (inst2 G i y ≐ inst2 G a y) := by
  have h := joint_laws (Γ := Γ) F G N y
  exact .andI (index_spec h hi).andE₂ (joint_eq (related_rep h hi))

#print axioms joint_size_pos
#print axioms joint_index_iff
#print axioms joint_row

end LeanProofs.IPRA.Foundations.BoundedClasses

import IPRADerivations.Foundations.GeneratedModels.RectangleCounting

/-! # Comparing two rectangles by a pair of coordinate maps

Pack the image using the width of the target rectangle. The second
coordinate lies below this width, so uniqueness of Euclidean division
recovers both coordinates from the packed value. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {M R N T : PTm 1}

private def rectangleCode (f g : PTm 3) (T : PTm 1) : PTm 3 :=
  inst1 T (var 2) * f + g

private theorem rectangleCode_at (f g : PTm 3) (T i j : PTm 1) :
    inst3 (rectangleCode f g T) i j (var 0) =
      T * inst3 f i j (var 0) + inst3 g i j (var 0) := by
  simp only [inst3,rectangleCode,PTm.subst_add,PTm.subst_mul,subst_inst1,Syn.subst_var,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

theorem rectangle_embedding (f g : PTm 3)
    (into : ∀ i j, lt i M ∈ theory D x → lt j R ∈ theory D x →
      lt (inst3 f i j (var 0)) N ∈ theory D x ∧ lt (inst3 g i j (var 0)) T ∈ theory D x)
    (inj : ∀ i j u v, lt i M ∈ theory D x → lt j R ∈ theory D x →
      lt u M ∈ theory D x → lt v R ∈ theory D x →
      (inst3 f i j (var 0) ≐ inst3 f u v (var 0)) ∈ theory D x →
      (inst3 g i j (var 0) ≐ inst3 g u v (var 0)) ∈ theory D x →
      (i ≐ u) ∈ theory D x ∧ (j ≐ v) ∈ theory D x) :
    le (M * R) (N * T) ∈ theory D x := by
  refine rectangle_injection (rectangleCode f g T) ?_ ?_
  · intro i j hi hj
    rw [rectangleCode_at]
    obtain ⟨a,b⟩ := into i j hi hj
    ipra_derive [a,b]
    exact lt_congr (congrAdd (mul_comm _ _) (.eqRefl _)) (.eqRefl _) (Order.mul_add_lt_mul a b)
  intro i j u v hi hj hu hv eq
  rw [rectangleCode_at,rectangleCode_at] at eq
  obtain ⟨a,b⟩ := mem_and_iff.mp (ipra_fact [eq,l := (into i j hi hj).2,r := (into u v hu hv).2] =>
    euclid_unique eq l r)
  exact inj i j u v hi hj hu hv a b

#print axioms rectangle_embedding

end LeanProofs.IPRA.Foundations.GeneratedModels

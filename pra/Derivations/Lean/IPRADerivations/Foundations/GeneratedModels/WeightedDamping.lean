import IPRADerivations.Foundations.GeneratedModels.WeightedCutoff
import IPRADerivations.Foundations.ProductLoss

/-! # Comparing two products over the same selected rows

Damping replaces a selected inverse Euler factor d/(d+1) by
(d+E/V)/(d+1). Inactive rows still contribute 1. A charge for the
length of each row controls the relative increase of the product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.SumTactics (inst2_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Numerator over the common denominator (d+e)V, where e is the selection bit. -/
def inverseBody (U F V E : PTm 2) : PTm 2 := base U * V + eqb F zero * E

theorem inverse_at (U F V E : PTm 2) (i z : PTm n) :
    inst2 (inverseBody U F V E) i z =
      inst2 (base U) i z * inst2 V i z + mark F i z * inst2 E i z := by
  simp only [inverseBody,mark,inst2,PTm.subst_add,PTm.subst_mul,subst_eqb,ConciseIPRA.PTm.subst_zero]

private theorem local_loss {e X l d c T u v : PTm n}
    (price : Γ ⊢[PRAAx] le (e*X*l) (d*c))
    (loss : Γ ⊢[PRAAx] le (T*u) (v*l)) :
    Γ ⊢[PRAAx] le (d*v) (d*v+e*u) ⋏
      le (X*T*(d*v+e*u)) (X*T*(d*v) + (d*v+e*u)*c) := by
  refine .andI (le_add_right _ _) ?_
  ipra_le 𝔞 v * sl price + 𝔞 e * 𝔞 X * sl loss + 𝔞 e * 𝔞 u * 𝔞 c

variable {D : PRAModel} {x : D.V} {N X T z y : PTm 1}

theorem inverse_product_le (U F V E C : PTm 2) (length : PTm 1 → PTm 1)
    (pos : le one (X*T) ∈ theory D x)
    (budget : le (two * ap2 (sumF C) N y) (X*T) ∈ theory D x)
    (cost : ∀ i, lt i N ∈ theory D x →
      le (mark F i z * X * length i) (inst2 (base U) i z * inst2 C i y) ∈ theory D x)
    (loss : ∀ i, lt i N ∈ theory D x →
      le (T * inst2 E i z) (inst2 V i z * length i) ∈ theory D x) :
    le (ap2 (prodF (inverseBody U F V E)) N z)
      (two * (denominator U N z * ap2 (prodF V) N z)) ∈ theory D x := by
  have rows : ProductLoss.localBounds (inverseBody U F V E) (base U * V) C N z y (X*T)
      ∈ theory D x := by
    rw [ProductLoss.localBounds,bounded_iff D x]
    case q => exact ⟨trivial,trivial⟩
    intro i hi
    simp only [Fm.subst_and,subst_le,PTm.subst_mul,PTm.subst_add,subst_inst2,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    simp only [inverse_at,inst2_mul]
    exact ipra_fact [a := cost i hi,b := loss i hi] => local_loss a b
  ipra_derive [pos,budget,rows]
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (prod_mul_body (base U) V N z))
    (ProductLoss.half _ _ _ _ _ _ pos budget rows)

#print axioms inverse_at
#print axioms inverse_product_le

end LeanProofs.IPRA.Foundations.WeightedSelection

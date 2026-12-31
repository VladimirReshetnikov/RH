import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTensorUnit

/-! # Integral imaginary action after adjoining a binary cyclotomic factor

Tensor the middle power of the binary generator with the unit of the
other order. An integral unit suffices for integrality of the action.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open RationalBlockTriangular (matNeg)
open RationalCoupled (imaginary imaginary_action)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (identityMat matEq matMul)
open RationalStarAlgebraTraceForm (regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : TraceOrder n} {s h : PTm n}

/-- Adjoining a cyclotomic factor preserves integrality of the unit column. -/
theorem cyclotomic_tensor_unit (k : ℕ) (hk : 1 ≤ k) (hs : Γ ⊢[PRAAx] le one s)
    (base : Γ ⊢[PRAAx] A.valid ⋏ integerRect A.a A.dim one) :
    let T := (cyclotomic (num (k+1)) (num k) s).tensor A
    Γ ⊢[PRAAx] T.valid ⋏ integerRect T.a T.dim one := by
  have v := cyclotomic_num k hk hs
  have u := standard_unit (A := cyclotomic (num (k+1)) (num k) s) v.andE₁ rfl
  exact .andI (tensor_valid v base.andE₁) (tensor_unit v base.andE₁ u base.andE₂)

/-- The imaginary column needs no integrality hypothesis on the base unit. -/
theorem binary_imaginary_unit (e : PTm n) (v : Γ ⊢[PRAAx] A.valid)
    (dim : Γ ⊢[PRAAx] ((binary e).tensor A).dim ≐ h) :
    let T := (binary e).tensor A
    Γ ⊢[PRAAx] imaginary T.E T.a T.C h ((binary e).extend A (binaryUnit e)) :=
  (marked_at (tensor_marked (binary_marked e) v) dim).andE₂

/-- The regular action of the embedded imaginary unit is an integral
square root of minus the identity in the specified dimension. -/
theorem binary_imaginary (e : PTm n) (v : Γ ⊢[PRAAx] A.valid)
    (u : Γ ⊢[PRAAx] integerRect A.a A.dim one)
    (dim : Γ ⊢[PRAAx] ((binary e).tensor A).dim ≐ h) :
    let i := (binary e).extend A (binaryUnit e)
    let J := regRep ((binary e).tensor A).E h i
    Γ ⊢[PRAAx] integerRect J h h ⋏ matEq (matMul J J h h h) (matNeg (identityMat h) h h) h h := by
  intro i J
  have order := tensor_valid (binary_marked e).andE₁ v
  have mid : Γ ⊢[PRAAx] lt (pw two e) (pw two (succ e)) :=
    pw_lt_pw_exp (le_refl two) (le_refl (succ e))
  have col : Γ ⊢[PRAAx] integerRect i ((binary e).tensor A).dim one :=
    integer_tensor order.andE₁ (integer_column (integer_identity _) mid) u
  ipra_rw [dim] at col using [subst_integerRect]
  unfold valid at order
  ipra_rw [dim] at order using [subst_boundedOrder]
  exact .andI (integer_regular order.andE₂.andE₂.andE₁ col)
    (imaginary_action order.andE₂.andE₁ (binary_imaginary_unit e v dim)).andE₁

#print axioms cyclotomic_tensor_unit
#print axioms binary_imaginary_unit
#print axioms binary_imaginary

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclicData
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticStar
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation

/-! # Two regular actions on a tensor product with a final factor

A cyclic generator acts on the leading coordinates and a regular matrix
acts on the final coordinate. Prepending a new cyclic factor preserves
both actions and the factorization of conjugation. Only the matrices
need reassociation. The order keeps its original parentheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalKroneckerProduct (matKron subst_matKron matKron_assoc matKron_congr_matEq matKron_id)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol inRegAlg subst_inRegAlg inRegAlg_congr_matEq inRegAlg_id)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalQuadratic

theorem companion_regular (c : PTm n) :
    Γ ⊢[PRAAx] inRegAlg (basis c) (stdCol two zero) two (companion c) :=
  inRegAlg_congr_matEq (matEq_of_eq (basis_one c))
    (RationalMetricGraph.regular_entry (algebra c).andE₁ (le_refl two))

end RationalQuadratic

namespace RationalMetricGraph.TraceOrder.CyclicData

variable {A B : CyclicData n} {D R : TraceOrder n} {q m k h : PTm n}

structure Extension (Γ : List (Fm PTm n)) (A : CyclicData n) (D R : TraceOrder n) : Prop where
  valid : Γ ⊢[PRAAx] R.valid
  dim : Γ ⊢[PRAAx] R.dim ≐ A.order.dim*D.dim
  left : Γ ⊢[PRAAx] inRegAlg R.E R.a R.dim
    (matKron A.generator.T (identityMat D.dim) A.order.dim A.order.dim D.dim D.dim)
  right : ∀ {V}, (Γ ⊢[PRAAx] inRegAlg D.E D.a D.dim V) →
    (Γ ⊢[PRAAx] inRegAlg R.E R.a R.dim
      (matKron (identityMat A.order.dim) V A.order.dim A.order.dim D.dim D.dim))
  star : Γ ⊢[PRAAx] matEq R.C
    (matKron A.order.C D.C A.order.dim A.order.dim D.dim D.dim) R.dim R.dim

theorem Split.extend (s : Split Γ q A) (v : Γ ⊢[PRAAx] D.valid) :
    Extension Γ A D (A.order.tensor D) := by
  have t := tensor_valid s.generator.valid v
  have alg := t.andE₂.andE₁.andE₁.andE₁
  refine ⟨t, .eqRefl _, ?_, ?_, matEq_refl _ _ _⟩
  · exact tensor_generator_regular t.andE₁ alg s.generator.regular
      (inRegAlg_id _ _ _ v.andE₂.andE₁.andE₁.andE₁)
  · intro V reg
    exact tensor_generator_regular t.andE₁ alg
      (inRegAlg_id _ _ _ s.generator.valid.andE₂.andE₁.andE₁.andE₁) reg

private theorem regroup (X Y Z r : PTm n) (d : Γ ⊢[PRAAx] h ≐ m*k) :
    Γ ⊢[PRAAx] matEq (matKron X (matKron Y Z m m k k) r r h h)
      (matKron (matKron X Y r r m m) Z (r*m) (r*m) k k) (r*h) (r*h) := by
  ipra_rw [d,← mul_assoc r m k] using [subst_matEq,subst_matKron]
  exact matEq_symm (matKron_assoc X Y Z r r m k)

theorem Split.prepend (s : Split Γ q A) (b : Extension Γ B D R) :
    Extension Γ (A.tensor B) D (A.order.tensor R) := by
  let r := A.order.dim
  let m := B.order.dim
  let k := D.dim
  let S := A.order.tensor R
  have t := tensor_valid s.generator.valid b.valid
  have d := (congrMul (.eqRefl r) b.dim).eqTrans (mul_assoc r m k).eqSymm
  have lift {X Y Z : PTm n} (x : Γ ⊢[PRAAx] inRegAlg A.order.E A.order.a r X)
      (yz : Γ ⊢[PRAAx] inRegAlg R.E R.a R.dim (matKron Y Z m m k k)) :
      Γ ⊢[PRAAx] inRegAlg S.E S.a S.dim (matKron (matKron X Y r r m m) Z (r*m) (r*m) k k) :=
    inRegAlg_congr_matEq (regroup X Y Z r b.dim)
      (tensor_generator_regular t.andE₁ t.andE₂.andE₁.andE₁.andE₁ x yz)
  refine ⟨t, d, lift s.generator.regular b.left, ?_, ?_⟩
  · intro V reg
    have id := inRegAlg_id _ _ _ s.generator.valid.andE₂.andE₁.andE₁.andE₁
    exact inRegAlg_congr_matEq
      (matEq_congr (.eqRefl _) (.eqRefl _) d.eqSymm d.eqSymm
        (matKron_congr_matEq (matKron_id r m) (matEq_refl V k k)))
      (lift id (b.right reg))
  · exact matEq_trans (matKron_congr_matEq (matEq_refl A.order.C r r) b.star)
      (regroup A.order.C B.order.C D.C r b.dim)

theorem Extension.actions {V : PTm n} (e : Extension Γ A D R)
    (dm : Γ ⊢[PRAAx] A.order.dim ≐ m) (dk : Γ ⊢[PRAAx] D.dim ≐ k)
    (dh : Γ ⊢[PRAAx] R.dim ≐ h) (v : Γ ⊢[PRAAx] inRegAlg D.E D.a D.dim V) :
    Γ ⊢[PRAAx] inRegAlg R.E R.a h (matKron A.generator.T (identityMat k) m m k k) ⋏
      inRegAlg R.E R.a h (matKron (identityMat m) V m m k k) ⋏
      matEq R.C (matKron A.order.C D.C m m k k) h h := by
  ipra_rw [← dm,← dk,← dh] using [subst_inRegAlg,subst_matKron,subst_identityMat,subst_matEq]
  exact .andI e.left (.andI (e.right v) e.star)

#print axioms RationalQuadratic.companion_regular
#print axioms Split.extend
#print axioms Split.prepend
#print axioms Extension.actions

end RationalMetricGraph.TraceOrder.CyclicData
end LeanProofs.IPRA.Analysis

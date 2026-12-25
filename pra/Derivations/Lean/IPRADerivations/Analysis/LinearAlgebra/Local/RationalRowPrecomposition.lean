import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGaussianEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Precomposing a pair of rows with a rectangular map -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalRowEvaluation

open_ipra
open ComplexLogarithmRemainder (subst_scale subst_mul)
open GaussianRootAlgebra (subst_sub)
open RationalMatrixAlgebra (matMul cell_congr matMul_assoc_code)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem precompose (U V T d m X : PTm n) :
    Γ ⊢[PRAAx] evaluate (matMul U T one m d) (matMul V T one m d) d X ≐
      evaluate U V m (matMul T X m d one) := by
  have a := congrFst (cell_congr (matMul_assoc_code (Γ := Γ) U T X one m d one)
    (.eqRefl zero) (.eqRefl zero))
  have b := congrFst (cell_congr (matMul_assoc_code (Γ := Γ) V T X one m d one)
    (.eqRefl zero) (.eqRefl zero))
  exact congrPairT (congrPairT (congrFst a) (congrSnd a)) (congrPairT (congrFst b) (congrSnd b))

/-- It suffices that the linear map preserve this particular product. -/
theorem precompose_defect (Q U V : PTm n) {E F T d m X Y : PTm n}
    (prod : Γ ⊢[PRAAx] matMul T (algMul E d X Y) m d one ≐
      algMul F m (matMul T X m d one) (matMul T Y m d one)) :
    Γ ⊢[PRAAx] defect E d Q (matMul U T one m d) (matMul V T one m d) X Y ≐
      defect F m Q U V (matMul T X m d one) (matMul T Y m d one) := by
  unfold defect
  ipra_rw [precompose U V T d m (algMul E d X Y),precompose U V T d m X,
    precompose U V T d m Y,prod] using [subst_sub,subst_scale,subst_mul,subst_evaluate]

#print axioms precompose
#print axioms precompose_defect

end LeanProofs.IPRA.Analysis.RationalRowEvaluation

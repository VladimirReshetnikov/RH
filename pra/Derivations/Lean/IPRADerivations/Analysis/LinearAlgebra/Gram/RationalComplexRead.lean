import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexDot
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode

/-! # Pulling a pair of rational rows back along a matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianRationalHorner (qmul qmul_canonical)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl)
open RationalGaussianEmbedding (embed)
open RationalGaussianRealPart (real_product imag_product)
open RationalMatrixAlgebra (matMul matMul_assoc_code cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem complexDot_matrix (R S d K h G : PTm n) :
    Γ ⊢[PRAAx] complexDot R S d (matMul K G d h one) ≐
      complexDot (matMul R K one d h) (matMul S K one d h) h G :=
  congrPairT (cell_congr (matMul_assoc_code R K G one d h one).eqSymm (.eqRefl _) (.eqRefl _))
    (cell_congr (matMul_assoc_code S K G one d h one).eqSymm (.eqRefl _) (.eqRefl _))

/-- Arbitrary representatives for the two row entries give the same product code. -/
theorem product_read {r s z : PTm n} (b : PTm n)
    (re : Γ ⊢[PRAAx] rationalEq r (fstT z)) (im : Γ ⊢[PRAAx] rationalEq s (sndT z)) :
    Γ ⊢[PRAAx] qmul z (embed b) ≐ qmul (pairT r s) (embed b) := by
  have h := rationalEq_refl (Γ := Γ) b
  have f := multiply_rationalEq_congr (rationalEq_congr (fst_pair r s).eqSymm (.eqRefl _) re) h
  have g := multiply_rationalEq_congr (rationalEq_congr (snd_pair r s).eqSymm (.eqRefl _) im) h
  exact (qmul_canonical _ _).andE₁.eqTrans ((congrPairT
    ((real_product _ _).eqTrans (f.eqSymm.eqTrans (real_product _ _).eqSymm))
    ((imag_product _ _).eqTrans (g.eqSymm.eqTrans (imag_product _ _).eqSymm))).eqTrans
      (qmul_canonical _ _).andE₁.eqSymm)

#print axioms complexDot_matrix
#print axioms product_read

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing

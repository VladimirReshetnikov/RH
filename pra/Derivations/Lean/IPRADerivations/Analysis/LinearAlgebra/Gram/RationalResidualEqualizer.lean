import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualBlock
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingShear

/-! # Residuals modulo an equalizer

Subtracting any linear combination of columns in the equalizer preserves
the difference of the images. For isometries this also preserves the
pairing difference, without an invertibility assumption on either Gram matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalLocalExceptional (matMul_neg_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (independentModulo)
open RationalResidualBlock (residual coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem equalizer_shift {U V W a b p : PTm n} (C m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul U W a b p) (matMul V W a b p) a p) :
    let A := matNeg (matMul W C b p m) b m
    Γ ⊢[PRAAx] matEq (matMul U A a b m) (matMul V A a b m) a m := by
  have prod := matEq_trans (matEq_symm (matMul_assoc U W C a b p m))
    (matEq_trans (matMul_congr_left C a p m eq) (matMul_assoc V W C a b p m))
  exact matEq_trans (matMul_neg_right U _ a b m)
    (matEq_trans (matNeg_congr_matEq prod) (matEq_symm (matMul_neg_right V _ a b m)))

theorem residual_independent (H U V W X O b p m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul U W b b p) (matMul V W b b p) b p)
    (ix : Γ ⊢[PRAAx] independentModulo U V X O b b m) :
    Γ ⊢[PRAAx] independentModulo U V (residual H W X b p m) O b b m :=
  matEq_trans (matMul_congr_right O m b m
    (difference_shear X (equalizer_shift (coefficients H W X b p m) m eq))) ix

theorem residual_pairing (G H U V W W' X Y b p q m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (matMul U W b b p) (matMul V W b b p) b p)
    (eq' : Γ ⊢[PRAAx] matEq (matMul U W' b b q) (matMul V W' b b q) b q)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b) :
    Γ ⊢[PRAAx] matEq (pairingDifference G H U V
      (residual H W X b p m) (residual H W' Y b q m) b m)
      (pairingDifference G H U V X Y b m) m m :=
  shear_invariance G H U V X Y _ _ b m hu hv
    (equalizer_shift (coefficients H W X b p m) m eq)
    (equalizer_shift (coefficients H W' Y b q m) m eq')

#print axioms residual_independent
#print axioms residual_pairing

end LeanProofs.IPRA.Analysis.PairedDiscriminants

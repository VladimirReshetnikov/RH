import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectRight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerExtension

/-! # Tensoring packed congruences with a fixed integral matrix -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalKroneckerProduct (matKron matKron_sub_left matKron_scale_left matKron_congr_matEq)
open RationalIntegralBlocks (integer_kron)

theorem rectKey_kron (hm : Γ ⊢[PRAAx] le one M)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (iz : Γ ⊢[PRAAx] integerRect Z a b)
    (e : Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey Y q t M) :
    Γ ⊢[PRAAx] rectKey (matKron X Z q t a b) (q*a) (t*b) M ≐
      rectKey (matKron Y Z q t a b) (q*a) (t*b) M := by
  have d := rectKey_quotient hm ix iy e
  exact rectKey_same hm (integer_kron ix iz) (integer_kron iy iz) (integer_kron d.andE₁ iz)
    (matEq_trans (matEq_symm (matKron_sub_left X Y Z q t a b))
      (matEq_trans (matKron_congr_matEq d.andE₂ (matEq_refl Z a b)) (matKron_scale_left _ _ Z q t a b)))

#print axioms rectKey_kron

end LeanProofs.IPRA.Analysis.RationalLatticeBox

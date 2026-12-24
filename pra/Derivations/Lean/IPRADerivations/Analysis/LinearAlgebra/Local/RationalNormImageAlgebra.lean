import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Combining two transfers through a multiplication kernel

From αβ = mγ and βZ = mU obtain αU = γZ. The relation γP + mQ = e
then expresses Z as P·(αU) + Q·(mZ), so the same coefficients
combine the witnesses for the two transfers. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (view)
open RationalBlockTriangular (matAdd)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (isCommRatAlg algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d m t s : PTm n}

theorem transfer_product {a z Az w : PTm n} (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hν : Γ ⊢[PRAAx] matEq (algMul E d a z) Az d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d t Az) (algMul E d s w) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d (algMul E d t a) z) (algMul E d s w) d one := by
  ipra_alg_expr c with [hν,eq]
  linear_combination view c t * hν + eq

variable {α β γ δ U Z P Q W₁ W₂ : PTm n}

theorem transfer_quotient (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hm : Γ ⊢[PRAAx] le one m)
    (ab : Γ ⊢[PRAAx] matEq (algMul E d α β) (scaleMat (natCode m) γ d one) d one)
    (bz : Γ ⊢[PRAAx] matEq (algMul E d β Z) (scaleMat (natCode m) U d one) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d α U) (algMul E d γ Z) d one := by
  apply cancel_scale hm
  ipra_alg_expr c with [ab,bz]
  linear_combination view c Z * ab - view c α * bz

theorem combine_transfer (c : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (hm : Γ ⊢[PRAAx] le one m)
    (ab : Γ ⊢[PRAAx] matEq (algMul E d α β) (scaleMat (natCode m) γ d one) d one)
    (bz : Γ ⊢[PRAAx] matEq (algMul E d β Z) (scaleMat (natCode m) U d one) d one)
    (split : Γ ⊢[PRAAx] matEq (matAdd (algMul E d γ P) (scaleMat (natCode m) Q d one)
      d one) e d one)
    (unit : Γ ⊢[PRAAx] matEq δ (scaleMat (natCode m) e d one) d one)
    (h₁ : Γ ⊢[PRAAx] matEq (algMul E d (algMul E d t α) U) (algMul E d s W₁) d one)
    (h₂ : Γ ⊢[PRAAx] matEq (algMul E d (algMul E d t δ) Z) (algMul E d s W₂) d one) :
    Γ ⊢[PRAAx] matEq (algMul E d t Z)
      (algMul E d s (matAdd (algMul E d P W₁) (algMul E d Q W₂) d one)) d one := by
  have au := transfer_quotient c hm ab bz
  ipra_alg_expr c with [au,split,unit,h₁,h₂]
  linear_combination
    view c P * h₁ + view c Q * h₂ - view c t * view c P * au -
    view c t * view c Q * view c Z * unit - view c t * view c Z * split

#print axioms transfer_product
#print axioms transfer_quotient
#print axioms combine_transfer

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

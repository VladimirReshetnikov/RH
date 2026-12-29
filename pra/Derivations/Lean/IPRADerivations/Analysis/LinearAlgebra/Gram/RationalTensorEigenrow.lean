import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationRow
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorBasis
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerAction

/-! # Evaluation of a tensor basis at a prime power

Each basis matrix is the Kronecker product of its two factors.
The two eigenvalues multiply and the tensor of the unit columns
still evaluates to one at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerBasis_at integral_of_integer)
open RationalKroneckerProduct (matKron subst_matKron integralRect_matKron kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalMatrixValuation (subst_actsLeft actsLeft_kron_row kron_normalizedAt)
open RationalMetricGraph (tensorBasis subst_tensorBasis tensorBasis_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k E F A B L R u v h d : PTm n}

theorem hasLeftValue_kron (hp : Γ ⊢[PRAAx] prime p)
    (il : Γ ⊢[PRAAx] integralRect p L one h) (ir : Γ ⊢[PRAAx] integralRect p R one d)
    (ib : Γ ⊢[PRAAx] integralRect p B d d)
    (x : Γ ⊢[PRAAx] hasLeftValue p k A h L) (y : Γ ⊢[PRAAx] hasLeftValue p k B d R) :
    Γ ⊢[PRAAx] hasLeftValue p k (matKron A B h h d d) (h*d) (matKron L R one h one d) := by
  unfold hasLeftValue at x
  ipra_obtain a := x with [hp,il,ir,ib,y] using [subst_prime,subst_integralRect,subst_hasLeftValue,
    subst_actsLeft,subst_matKron]
  unfold hasLeftValue at y
  ipra_obtain b := y with [hp,il,ir,ib,a] using [subst_prime,subst_integralRect,subst_hasLeftValue,
    subst_actsLeft,subst_matKron]
  exact hasLeftValue_of_actsLeft (actsLeft_kron_row hp il ir ib a b)

theorem basisEigenrow_kron (hp : Γ ⊢[PRAAx] prime p)
    (il : Γ ⊢[PRAAx] integralRect p L one h) (ir : Γ ⊢[PRAAx] integralRect p R one d)
    (ib : Γ ⊢[PRAAx] integerBasis F d)
    (x : Γ ⊢[PRAAx] basisEigenrow p k E h L) (y : Γ ⊢[PRAAx] basisEigenrow p k F d R) :
    Γ ⊢[PRAAx] basisEigenrow p k (tensorBasis E F h d) (h*d) (matKron L R one h one d) := by
  unfold basisEigenrow
  ipra_enter [hi] with [hp,il,ir,ib,x,y] using [subst_prime,subst_integralRect,subst_integerBasis,
    subst_basisEigenrow,subst_hasLeftValue,subst_entry,subst_tensorBasis,subst_matKron]
  have hj := (div_mod_at (x := var 0) (lt_factor_right hi)).andE₂
  ipra_rw [tensorBasis_at _ _ hi] using [subst_hasLeftValue]
  exact hasLeftValue_kron hp il ir (integral_of_integer hp (integerBasis_at ib hj))
    (basisEigenrow_at x (kron_quo_lt hi)) (basisEigenrow_at y hj)

theorem unitBasisEigenrow_kron (hp : Γ ⊢[PRAAx] prime p)
    (ib : Γ ⊢[PRAAx] integerBasis F d)
    (x : Γ ⊢[PRAAx] unitBasisEigenrow p k E u h L)
    (y : Γ ⊢[PRAAx] unitBasisEigenrow p k F v d R) :
    Γ ⊢[PRAAx] unitBasisEigenrow p k (tensorBasis E F h d) (matKron u v h one d one)
      (h*d) (matKron L R one h one d) := by
  ipra_obtain ⟨iu,il,lu,xeig⟩ := x
  ipra_obtain ⟨iv,ir,rv,yeig⟩ := y
  have col := integralRect_matKron _ _ _ _ _ _ _ hp iu iv
  have row := integralRect_matKron _ _ _ _ _ _ _ hp il ir
  ipra_rw [one_mul one] at col using [subst_integralRect]
  ipra_rw [one_mul one] at row using [subst_integralRect]
  exact .andI col (.andI row (.andI (kron_normalizedAt hp ir iv lu rv)
    (basisEigenrow_kron hp il ir ib xeig yeig)))

#print axioms hasLeftValue_kron
#print axioms basisEigenrow_kron
#print axioms unitBasisEigenrow_kron

end LeanProofs.IPRA.Analysis.RationalSplitColumn

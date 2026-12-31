import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInversePowers
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKrylovMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerTransport
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Transporting inverse columns along a Krylov matrix

Assume a left inverse R of T intertwines C with T and C fixes X.
Then C takes the forward orbit of X to the orbit under R. For a
column V whose product by the k-th basis element is the unit,
the image of V is therefore C applied to the k-th Krylov column.
Only the power transport law is needed for the change of coordinates. -/

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalRegularTransport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalCyclicAction (power power_mul_inverse power_intertwine)
open RationalKrylovMatrix (krylov krylov_at krylov_zero)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E T R C X V m k : PTm n}

/-- An involution reversing T supplies the required inverse and intertwining. -/
theorem inverse_of_reversal
    (invol : Γ ⊢[PRAAx] matEq (matMul C C m m m) (identityMat m) m m)
    (rev : Γ ⊢[PRAAx] matEq (matMul T (matMul C T m m m) m m m) C m m) :
    let R := matMul C (matMul T C m m m) m m m
    Γ ⊢[PRAAx] matEq (matMul R T m m m) (identityMat m) m m ⋏
      matEq (matMul R C m m m) (matMul C T m m m) m m := by
  intro R
  exact .andI
    (matEq_trans (matMul_replace_right C m (matEq_trans (matMul_assoc T C T m m m m) rev)) invol)
    (matMul_replace_right C m (matMul_inverse_pair_right T m invol))

theorem inverse_column_transport (hk : Γ ⊢[PRAAx] lt k m)
    (law : Γ ⊢[PRAAx] powerTransport E (krylov T X m) T m)
    (inv : Γ ⊢[PRAAx] matEq (matMul R T m m m) (identityMat m) m m)
    (turn : Γ ⊢[PRAAx] matEq (matMul R C m m m) (matMul C T m m m) m m)
    (fixed : Γ ⊢[PRAAx] matEq (matMul C X m m one) X m one)
    (ev : Γ ⊢[PRAAx] matEq (matMul (entry E k) V m m one) (stdCol m zero) m one) :
    let J := krylov T X m
    Γ ⊢[PRAAx] matEq (matMul J V m m one)
      (matMul C (matMul J (stdCol m k) m m one) m m one) m one := by
  intro J
  have hit : Γ ⊢[PRAAx] matEq (matMul (power T m k) (matMul J V m m one) m m one) X m one :=
    ipra_chain matEq_trans [
      matMul_replace_left V one (matEq_symm (powerTransport_at law hk)),
      matMul_replace_right J m ev, krylov_zero T X (le_trans (Common.one_le_succ k) hk)]
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_inverse_pair_left (matMul J V m m one) one (power_mul_inverse k inv)),
    matMul_congr_right (power R m k) m m one (matEq_trans hit (matEq_symm fixed)),
    matMul_replace_left X one (power_intertwine k turn),
    matMul_replace_right C m (matEq_symm (krylov_at T X hk))]

#print axioms inverse_of_reversal
#print axioms inverse_column_transport

end LeanProofs.IPRA.Analysis.RationalRegularTransport

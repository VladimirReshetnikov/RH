import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBasisAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInverseColumnTransport
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseColumn

/-! # Conjugation in the ascending cyclotomic basis

Transporting the inverse powers has the same effect as conjugating
the transported ordinary powers. This works over the rationals without
any assumption on the determinant of the Krylov matrix. -/

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicPowerColumn (baseTable subst_baseTable)
open RationalKrylovMatrix (krylov subst_krylov)
open RationalMatrixAlgebra
open RationalRegularTransport (powerTransport subst_powerTransport inverse_column_transport
  inverse_of_reversal)
open RationalStarAlgebraTraceForm (subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P T R C X : PTm n}

theorem inverse_power_transport (hP : Γ ⊢[PRAAx] le one P)
    (law : Γ ⊢[PRAAx] powerTransport (baseTable P) (krylov T X (phi P)) T (phi P))
    (inv : Γ ⊢[PRAAx] matEq (matMul R T (phi P) (phi P) (phi P)) (identityMat (phi P)) (phi P) (phi P))
    (turn : Γ ⊢[PRAAx] matEq (matMul R C (phi P) (phi P) (phi P))
      (matMul C T (phi P) (phi P) (phi P)) (phi P) (phi P))
    (fixed : Γ ⊢[PRAAx] matEq (matMul C X (phi P) (phi P) one) X (phi P) one) :
    let m := phi P
    let J := krylov T X m
    Γ ⊢[PRAAx] matEq (matMul J (rationalInversePowers P) m m m) (matMul C J m m m) m m := by
  intro m J
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hk] with [hP,law,inv,turn,fixed] using [J,m,subst_matEq,subst_matMul,subst_identityMat,
    subst_rationalInversePowers,subst_powerTransport,subst_krylov,subst_stdCol,subst_baseTable,phi]
  have h := inverse_column_transport hk law inv turn fixed (inverse_basis_column hP hk)
  exact ipra_chain matEq_trans [matMul_assoc _ _ _ _ _ _ _, h, matEq_symm (matMul_assoc _ _ _ _ _ _ _)]

theorem inverse_power_transport_of_reversal (hP : Γ ⊢[PRAAx] le one P)
    (law : Γ ⊢[PRAAx] powerTransport (baseTable P) (krylov T X (phi P)) T (phi P))
    (invol : Γ ⊢[PRAAx] matEq (matMul C C (phi P) (phi P) (phi P)) (identityMat (phi P)) (phi P) (phi P))
    (rev : Γ ⊢[PRAAx] matEq (matMul T (matMul C T (phi P) (phi P) (phi P)) (phi P) (phi P) (phi P))
      C (phi P) (phi P))
    (fixed : Γ ⊢[PRAAx] matEq (matMul C X (phi P) (phi P) one) X (phi P) one) :
    let m := phi P
    let J := krylov T X m
    Γ ⊢[PRAAx] matEq (matMul J (rationalInversePowers P) m m m) (matMul C J m m m) m m := by
  have r := inverse_of_reversal invol rev
  exact inverse_power_transport hP law r.andE₁ r.andE₂ fixed

#print axioms inverse_power_transport
#print axioms inverse_power_transport_of_reversal

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

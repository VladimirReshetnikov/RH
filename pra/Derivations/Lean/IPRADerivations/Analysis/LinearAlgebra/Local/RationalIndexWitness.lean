import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDeterminantTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMultiple
import IPRADerivations.DiophantineNumberTheory.NormTransfer

/-! # The bounded factor in a short matrix relation

The determinant identity gives the factor and its bound for any
positive coprime splitting. Avoidance of small primes is a separate
condition on how a caller uses the factor. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalShortMultiple

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.NormTransfer (transfer)
open LeanProofs.IPRA.Foundations.IntegerRoot (root bounds)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralAdjugate (weight)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L A B m t u C : PTm n}

theorem index_witness (il : Γ ⊢[PRAAx] integerMatrix L m)
    (ia : Γ ⊢[PRAAx] integerMatrix A m) (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u) (hm : Γ ⊢[PRAAx] le one m)
    (det : Γ ⊢[PRAAx] weight L m ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (rep : Γ ⊢[PRAAx] matEq (matMul L B m m m) (scaleMat (natCode u) A m m) m m)
    (live : Γ ⊢[PRAAx] le one (weight A m))
    (box : Γ ⊢[PRAAx] le (weight A m) (C*pw (root t m) m)) :
    let s := quo (weight A m) t
    Γ ⊢[PRAAx] le one s ⋏ le s C ⋏ weight A m ≐ t*s ⋏ weight B m ≐ s*pw u (pred m) := by
  have eq := (congrMul det.eqSymm (.eqRefl (weight B m))).eqTrans (weight_product il ia ib rep)
  exact transfer ht hu hm live box (bounds t hm).andE₁ cop eq

#print axioms index_witness

end LeanProofs.IPRA.Analysis.RationalShortMultiple

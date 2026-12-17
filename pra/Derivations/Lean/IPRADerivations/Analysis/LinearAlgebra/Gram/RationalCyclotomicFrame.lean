import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCyclotomicStar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorOrder

/-! # Prime-power trace witnesses in increasing exponent order -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalCyclotomic

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalBorderScale (border)
open RationalDeterminantOrder (dualWitness dual_congr dual_scalar dual_tensor prime_witness
  primeForm augmented)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalIntegralBlocks (integerBasis)
open RationalKroneckerProduct (matKron subst_matKron)
open RationalMatrixAlgebra
open RationalMetricGraph (boundedOrder power_top)
open RationalStarAlgebraTraceForm (stdCol basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h s m p : PTm n}

/-- In the power basis, exponent i has outer index i / s and inner index i mod s. -/
def metric (p m s : PTm n) := matKron (primeForm p m) (border s s) m m s s

def frame (m s : PTm n) := matKron (augmented m) (identityMat s) (m+one) m s s

theorem witness (hs : Γ ⊢[PRAAx] le one s) (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one) :
    Γ ⊢[PRAAx] dualWitness (metric p m s) (frame m s) (m*s) ((m+one)*s) (p*s) :=
  dual_tensor (prime_witness hp size) (dual_scalar s hs)

theorem integer_basis (hs : Γ ⊢[PRAAx] le one s) (hm : Γ ⊢[PRAAx] h ≐ s*m) :
    Γ ⊢[PRAAx] integerBasis (basis h s) h := by
  unfold integerBasis
  ipra_enter [hi] with [hs,hm] using [subst_integerMatrix,subst_entry,subst_basis]
  ipra_scope i sh _
  ipra_rw [basis_at (sh s) hi] using [subst_integerMatrix]
  exact shift_integral i hs hm

theorem order_of_metric (hs : Γ ⊢[PRAAx] le one s) (hp : Γ ⊢[PRAAx] le two p)
    (size : Γ ⊢[PRAAx] p ≐ m+one)
    (trace : Γ ⊢[PRAAx] matEq (metric p m s)
      (basisTraceGram (basis (m*s) s) (conjugation (m*s) s) (m*s)) (m*s) (m*s)) :
    Γ ⊢[PRAAx] boundedOrder (basis (m*s) s) (stdCol (m*s) zero) (conjugation (m*s) s)
      (m*s) (frame m s) ((m+one)*s) (p*s) := by
  have hm : Γ ⊢[PRAAx] le one m := by ipra_le! with [hp,size]
  have hh := Common.one_le_mul m s hm hs
  have dim : Γ ⊢[PRAAx] m*s ≐ s*m := mul_comm m s
  exact .andI hh (.andI (star hh hs dim) (.andI (integer_basis hs dim)
    (.andI (conjugation_integral hs dim) (.andI (power_top (basis_power hs dim) hh)
      (dual_congr trace (witness hs hp size))))))

#print axioms witness
#print axioms integer_basis
#print axioms order_of_metric

end LeanProofs.IPRA.Analysis.RationalCyclotomic

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerPrimeQuotient
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRegularRelations
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Removing a prime from a short vector relation

If A vanishes modulo q and AZ = uX with u prime to q, then X/q is
an integer column. The norm of X contains the full factor q^m. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_coprime_dvd)
open RationalCosetCode (weight_id)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralBlocks (integerRect integerBasis integer_regular integer_identity
  integer_quotient integral_of_integer)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalLocalModuleLength (pInvPow subst_pInvPow peDivRect peDivRect_matMul_right
  peDivRect_congr_matEq scaleMat_pPow_pInvPow)
open RationalMatrixAlgebra
open RationalMatrixValuation (divide_integral unscale natural_unit bound_of_divisible pPow_one)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep regRep_scale regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q A X Z m k r u E : PTm n}

theorem relation_divisible (hq : Γ ⊢[PRAAx] prime q) (cop : Γ ⊢[PRAAx] gcd q u ≐ one)
    (iz : Γ ⊢[PRAAx] integerRect Z k r) (kill : Γ ⊢[PRAAx] peDivRect q one A m k)
    (eq : Γ ⊢[PRAAx] matEq (matMul A Z m k r) (scaleMat (natCode u) X m r) m r) :
    Γ ⊢[PRAAx] peDivRect q one X m r := by
  have nd : Γ ⊢[PRAAx] neg (dvd q u) :=
    .impI (lt_irrefl one _ (le_congr (.eqRefl two)
      (eq_one_of_coprime_dvd (Common.pos_of_two_le hq.andE₁).wk cop.wk Prf.hyp0) hq.andE₁.wk))
  have pos : Γ ⊢[PRAAx] le one u :=
    Order.lt_of_le_of_ne (zero_le u) (.impI (nd.wk.impE (dvd_congr Prf.hyp0 (rem_zero q))))
  have d := peDivRect_congr_matEq hq (matEq_symm eq)
    (peDivRect_matMul_right hq kill (integral_of_integer hq iz))
  exact divide_integral hq (unscale hq (natural_unit hq pos nd) (bound_of_divisible hq d))

def quotientColumn (q X m : PTm n) := scaleMat (pInvPow q one) X m one
ipra_subst quotientColumn [subst_scaleMat,subst_pInvPow]

theorem column_quotient (hq : Γ ⊢[PRAAx] prime q) (base : Γ ⊢[PRAAx] integerBasis E m)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (div : Γ ⊢[PRAAx] peDivRect q one X m one) :
    let W := quotientColumn q X m
    Γ ⊢[PRAAx] integerRect W m one ⋏ norm E m X ≐ pw q m * norm E m W ⋏
      matEq X (scaleMat (natCode q) W m one) m one := by
  intro W
  have iw := integer_quotient hq ix div
  have eq : Γ ⊢[PRAAx] matEq X (scaleMat (natCode q) W m one) m one := by
    have e := scaleMat_pPow_pInvPow q one X m one hq
    ipra_rw [pPow_one] at e using [subst_matEq,subst_scaleMat]
    exact matEq_symm e
  have reg := matEq_trans (regRep_congr_matEq (E := E) eq) (regRep_scale _ _ _ _)
  have det := weight_product (integer_identity m) (integer_regular base iw) (integer_regular base ix)
    (matEq_trans (matMul_id_left (regRep E m X) m m) reg)
  exact .andI iw (.andI (((one_mul _).eqSymm.eqTrans
    (congrMul (weight_id m).eqSymm (.eqRefl _))).eqTrans det) eq)

#print axioms relation_divisible
#print axioms subst_quotientColumn
#print axioms column_quotient

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

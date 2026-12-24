import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDuality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitFactor
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CommonPrime

/-! # Coprimality of the determinant after adding a matrix multiple

A common prime divisor of t and the determinant of B + t Z would divide
the determinant of B. One digit of precision at that prime suffices.
The scalar case B = u I uses the absolute determinant u^m. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalCoprimeResidue

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (common_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime not_dvd_one_of_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_right)
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalBlockTriangular (matAdd matAdd_comm)
open RationalBorderScale (border border_abs)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_integral
  determinant_denominator_one denominator_valuation_zero)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integral_of_integer integer_border)
open RationalLocalDuality (peDivRect_det_unimodular)
open RationalLocalInversion (scaleMat scaleMat_scaleMat scaleMat_congr_matEq)
open RationalLocalModuleLength (pPow peDivRect peDivRect_congr_matEq peDivRect_scale_pPow)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_eq_of_add)
open RationalMatrixValuation (pPow_one)
open RationalOrthogonalBasis (natCode_inj)
open RationalPrimeCongruence (unit_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B Z m k p t u : PTm n}

theorem prime_multiple (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p t)
    (iz : Γ ⊢[PRAAx] integerRect Z m k) :
    Γ ⊢[PRAAx] peDivRect p one (scaleMat (natCode t) Z m k) m k := by
  let q := quo t p
  have e := (multiply_congr (pPow_one (Γ := Γ) p) (.eqRefl (natCode q))).eqTrans
    ((natCode_multiply p q).eqTrans (natCode_congr (factor_of_dvd div).eqSymm))
  exact peDivRect_congr_matEq hp (matEq_symm (matEq_trans
    (scaleMat_scaleMat (pPow p one) (natCode q) Z m k)
    (scaleMat_congr_matEq (rationalEq_of_eq e) (matEq_refl Z m k))))
    (peDivRect_scale_pPow hp (integral_of_integer hp (integer_scale q iz)))

theorem unit_of_congruence (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integralRect p A m m) (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (unit : Γ ⊢[PRAAx] neg (dvd p (weight B m)))
    (eq : Γ ⊢[PRAAx] peDivRect p one (matSub A B m m) m m) :
    Γ ⊢[PRAAx] neg (dvd p (weight A m)) := by
  have b := unit_value p (determinant B m) hp
    (determinant_integral _ _ _ hp (integralMatrix_of_integralRect ib)) unit
  have h := peDivRect_det_unimodular p one A B m hp ia ib b.andE₁
    (by ipra_zle sl (le_refl zero) with -ZT.toZ_eq b.andE₂) eq
  have v := ZT.eq_trans h.andE₂.andE₂.andE₁ b.andE₂
  have d := denominator_valuation_zero p (determinant A m) hp
    (determinant_integral _ _ _ hp (integralMatrix_of_integralRect ia))
  have z : Γ ⊢[PRAAx] val p (weight A m) ≐ zero :=
    (add_zero _).eqSymm.eqTrans (v.eqTrans ((zero_add _).eqTrans d))
  have pos : Γ ⊢[PRAAx] le one (weight A m) := h.andE₂.andE₁
  refine .impI ?_
  exact succ_ne_zero ((val_eq_succ_pred_of_dvd hp.andE₁.wk
    (Common.pos_of_one_le pos).wk Prf.hyp0).eqSymm.eqTrans z.wk)

theorem coprime_add (ht : Γ ⊢[PRAAx] le one t)
    (ia : Γ ⊢[PRAAx] integerMatrix A m) (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (iz : Γ ⊢[PRAAx] integerMatrix Z m) (cop : Γ ⊢[PRAAx] gcd t (weight B m) ≐ one)
    (eq : Γ ⊢[PRAAx] matEq A (matAdd B (scaleMat (natCode t) Z m m) m m) m m) :
    Γ ⊢[PRAAx] gcd t (weight A m) ≐ one := by
  apply Gcd.coprime_symm
  ipra_rcases eq_or_ne (gcd (weight A m) t) one as ok | bad with [ht,ia,ib,iz,cop,eq]
  · exact ok
  have h := common_prime (weight A m) t ht bad
  have hp := h.andE₁
  have div := h.andE₂.andE₂.andE₁
  have diff := matSub_eq_of_add (matEq_trans eq (matAdd_comm _ _ m m)) (matEq_refl B m m)
  have near := peDivRect_congr_matEq hp diff (prime_multiple hp div iz)
  refine .botE _ (.impE (unit_of_congruence hp (integral_of_integer hp ia)
    (integral_of_integer hp ib) ?_ near) h.andE₂.andE₁)
  exact .impI (.impE (not_dvd_one_of_prime hp).wk
    (dvd_congr cop.wk (gcd_greatest_of_dvd div.wk Prf.hyp0)))

theorem weight_border (u m : PTm n) :
    Γ ⊢[PRAAx] weight (border u m) m ≐ pw u m :=
  natCode_inj (rationalEq_trans (rationalEq_symm
    (abs_integer _ (determinant_denominator_one _ _ (integer_border u m)))) (border_abs u m))

theorem coprime_scalar (ht : Γ ⊢[PRAAx] le one t)
    (ia : Γ ⊢[PRAAx] integerMatrix A m) (iz : Γ ⊢[PRAAx] integerMatrix Z m)
    (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (eq : Γ ⊢[PRAAx] matEq A (matAdd (border u m) (scaleMat (natCode t) Z m m) m m) m m) :
    Γ ⊢[PRAAx] gcd t (weight A m) ≐ one :=
  coprime_add ht ia (integer_border u m) iz
    ((Gcd.congrGcd (.eqRefl t) (weight_border u m)).eqTrans (coprime_pow_right cop m)) eq

#print axioms prime_multiple
#print axioms unit_of_congruence
#print axioms coprime_add
#print axioms weight_border
#print axioms coprime_scalar

end LeanProofs.IPRA.Analysis.RationalCoprimeResidue

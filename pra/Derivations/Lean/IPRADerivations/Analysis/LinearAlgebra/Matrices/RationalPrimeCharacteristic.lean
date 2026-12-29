import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicPower
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicNilpotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinearPowerIntegral

/-! # Proper powers in prime dimension force an integral nilpotent shift

Primality forces the base of a proper power to be linear. The
coefficient of degree zero gives local integrality of its root,
including at the prime equal to the dimension. Translating the
interpolation grid gives nilpotence over the rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialLowPrefix (evaluate_congr)
open GaussianRationalCharacteristicPolynomial (subst_polynomial)
open GaussianRationalFiniteGridIdentity (subst_gridPoint)
open GaussianRationalHorner (subst_evaluate)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalReciprocal (subst_power)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalArithmetic (recode subst_recode recode_guard)
open RationalBivariateGridCoefficients (grid_point_embedding)
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power)
open RationalDeterminantPrimeIntegral (integral)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (embed_subtract subst_embed)
open RationalMatrixAlgebra (matEq integralRect)
open RationalRowSpanGaussianEmbedding (subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A m C d e : PTm n}

theorem prime_linear (hm : Γ ⊢[PRAAx] prime m) (he : Γ ⊢[PRAAx] le two e)
    (h : Γ ⊢[PRAAx] powerPresentation A m C d e) :
    Γ ⊢[PRAAx] powerPresentation A m C one m := by
  have ee := prime_eq_of_dvd hm he (dvd_of_multiple h.andE₁)
  have hd : Γ ⊢[PRAAx] d ≐ one := Common.mul_cancel_eq (Common.pos_of_two_le he)
    (ipra_chain [← h.andE₁,← ee,Common.mul_one_right' e])
  ipra_rw [hd,ee] at h using [subst_powerPresentation]
  exact h

theorem linear_grid (h : Γ ⊢[PRAAx] powerPresentation A m C one m) :
    Γ ⊢[PRAAx] linearPowerOnGrid A (recode (entry C one)) m := by
  unfold linearPowerOnGrid
  ipra_enter [_hi] with [h] using [subst_powerPresentation,subst_evaluate,subst_polynomial,
    subst_matrix,subst_qsub,subst_gridPoint,subst_embed,subst_recode,subst_entry,subst_power]
  ipra_scope i sh Δ
  have b := linear_grid_value i h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  refine ipra_chain [evaluate_congr ?_,power_value h b]
  exact (qsub_congr (grid_point_embedding i).eqSymm (.eqRefl _)).eqTrans (embed_subtract _ _).eqSymm

theorem linear_nilpotent (h : Γ ⊢[PRAAx] powerPresentation A m C one m) :
    Γ ⊢[PRAAx] matEq (power (translate A (recode (entry C one)) m) m m) (zeroMat m m) m m :=
  nilpotent_of_monomial (translated_monomial (linear_grid h))

theorem prime_power_shift (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (he : Γ ⊢[PRAAx] le two e)
    (h : Γ ⊢[PRAAx] powerPresentation A m C d e) :
    let a := recode (entry C one)
    Γ ⊢[PRAAx] integral p a ⋏ matEq (power (translate A a m) m m) (zeroMat m m) m m := by
  have f := prime_linear hm he h
  exact .andI (integral_of_constant_power hp (le_trans Common.one_le_two hm.andE₁) ha
    (recode_guard _) (rationalEq_of_eq (linear_constant f))) (linear_nilpotent f)

#print axioms prime_linear
#print axioms linear_grid
#print axioms linear_nilpotent
#print axioms prime_power_shift

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayleyHamilton
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalHorner

/-! # The characteristic polynomial at a finite place

Reduce the coefficients of the rational characteristic polynomial
at the same precision as its matrix argument. The leading coefficient
stays one and the whole packed evaluation vanishes, including when
the residue characteristic divides the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (integralRect_zeroMat)
open RationalCharacteristicVariation (coeff_integral
  characteristic_monic_annihilator monicAnnihilator)
open RationalMatrixAlgebra (integralRect subst_integralRect integral_congr)
open RationalMatrixHorner (coefficientsIntegral scalarHorner_integral)
open RationalPrimeDivisibility (subst_scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A m d y : PTm n}

theorem characteristic_integral (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] coefficientsIntegral RationalCharacteristicVariation.coefficients p m (pairT A m) := by
  unfold coefficientsIntegral
  ipra_enter [hi] with [hp,ha] using [Fermat.subst_prime,subst_integralRect,subst_pairT,
    RationalDeterminantPrimeIntegral.subst_integral,subst_inst2]
  exact integral_congr (.eqRefl _) (RationalCharacteristicVariation.coefficients_at _ _ _).eqSymm
    (coeff_integral hp ha (Order.le_of_lt_succ hi))

theorem localPack_annihilator (F : PTm 2) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m d y) :
    let G := residueCoefficients F
    let z := pairT p (pairT k y)
    Γ ⊢[PRAAx] inst2 G zero z ≐ one ⋏
      horner G (pw p k) m (localPack p k m m A) z (succ d) ≐ zero := by
  dsimp only
  refine .andI ?_ ?_
  · refine (residueCoefficients_at _ _ _ _ _).eqTrans ?_
    ipra_rw [kill.andE₁] using [subst_scalarResidue]
    exact scalar_residue_one hp (le_trans hp.andE₁ (le_base_pw hk))
  exact ipra_chain [← localPack_horner F hp hk ha hf (le_refl (succ d)),
    localPack_congr k hp (scalarHorner_integral F (succ d) hp ha hf)
      (integralRect_zeroMat _ _ _ hp) kill.andE₂,localPack_zero _ _ _ hp]

theorem local_cayley_hamilton (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) :
    let G := residueCoefficients RationalCharacteristicVariation.coefficients
    let z := pairT p (pairT k (pairT A m))
    Γ ⊢[PRAAx] inst2 G zero z ≐ one ⋏
      horner G (pw p k) m (localPack p k m m A) z (succ m) ≐ zero :=
  localPack_annihilator RationalCharacteristicVariation.coefficients hp hk ha (characteristic_integral hp ha)
    (characteristic_monic_annihilator _ _)

#print axioms characteristic_integral
#print axioms localPack_annihilator
#print axioms local_cayley_hamilton

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelBasis
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # The adjugate congruence at a coprime factor of the determinant

The kernel index divides a power of the modulus. It also divides the
absolute determinant of every nonsingular integral solution matrix.
For the adjugate of L at level t, the columns of L are solutions when
the absolute determinant is t u. If t and u are coprime the index
therefore divides t. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalCoprimeKernel

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalAlgebra (multiply_commutative)
open RationalBorderScale (border)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalIntegralAdjugate (weight adj integral)
open RationalIntegralBlocks (integerRect integer_border)
open RationalKernelProduct (levelRestriction order_eq recover)
open RationalLevelBasis (basis)
open RationalLocalInversion (scaleMat scaleMat_scaleMat scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {L m t u S r W R U q Y : PTm n}

theorem weight_dvd_power (h : Γ ⊢[PRAAx] levelRestriction t S m r W R U q) :
    Γ ⊢[PRAAx] dvd (weight S m) (pw t q) :=
  dvd_of_multiple ((order_eq h).eqSymm.eqTrans (mul_comm _ _))

theorem weight_dvd_solution (ht : Γ ⊢[PRAAx] le one t)
    (h : Γ ⊢[PRAAx] levelRestriction t S m r W R U q)
    (int : Γ ⊢[PRAAx] integerMatrix L m) (nz : Γ ⊢[PRAAx] nonzero (determinant L m))
    (iy : Γ ⊢[PRAAx] integerRect Y q m)
    (eq : Γ ⊢[PRAAx] matEq (matMul W L q m m) (scaleMat (natCode t) Y q m) q m) :
    Γ ⊢[PRAAx] dvd (weight S m) (weight L m) := by
  have sol := recover ht h int iy eq
  have prod := rationalEq_trans (rationalEq_symm (determinant_matMul _ _ _))
    (determinant_congr_matEq _ _ m sol.andE₂)
  exact (RationalIndexDivisor.index sol.andE₁ h.andE₂.andE₁ int nz
    (rationalEq_trans (rationalEq_of_eq (multiply_commutative _ _)) prod)).andE₁

theorem adjugate_mul (int : Γ ⊢[PRAAx] integerMatrix L m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant L m)) (eq : Γ ⊢[PRAAx] weight L m ≐ t*u) :
    Γ ⊢[PRAAx] matEq (matMul (adj L m) L m m m)
      (scaleMat (natCode t) (border u m) m m) m m := by
  have e := (natCode_multiply t u).eqTrans (natCode_congr eq.eqSymm)
  exact matEq_trans (RationalIntegralAdjugate.left int nz) (matEq_symm (matEq_trans
    (scaleMat_scaleMat (natCode t) (natCode u) (identityMat m) m m)
    (scaleMat_congr_matEq (rationalEq_of_eq e) (matEq_refl _ _ _))))

theorem weight_dvd (int : Γ ⊢[PRAAx] integerMatrix L m)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (eq : Γ ⊢[PRAAx] weight L m ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one) :
    Γ ⊢[PRAAx] dvd (weight (basis (adj L m) m m t) m) t := by
  have nz : Γ ⊢[PRAAx] nonzero (determinant L m) :=
    le_congr (.eqRefl _) eq.eqSymm (Common.one_le_mul _ _ ht hu)
  have h := (RationalLevelBasis.spec (integral int nz) ht (le_refl m)).andE₁
  have d := weight_dvd_solution ht h int nz (integer_border u m) (adjugate_mul int nz eq)
  have primeTo := Gcd.coprime_divisors (coprime_pow_left cop m) (weight_dvd_power h) (dvd_refl u)
  exact Gcd.gauss primeTo (dvd_congr (eq.eqTrans (mul_comm t u)) d)

theorem weight_le (int : Γ ⊢[PRAAx] integerMatrix L m)
    (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (eq : Γ ⊢[PRAAx] weight L m ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one) :
    Γ ⊢[PRAAx] le (weight (basis (adj L m) m m t) m) t :=
  dvd_le_of_pos (weight_dvd int ht hu eq cop) (Common.pos_of_one_le ht)

#print axioms weight_dvd_power
#print axioms weight_dvd_solution
#print axioms adjugate_mul
#print axioms weight_dvd
#print axioms weight_le

end LeanProofs.IPRA.Analysis.RationalCoprimeKernel

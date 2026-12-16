import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIntegerDeterminantSquare
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # Squared determinant bound for a natural multiple of an integer matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_congr subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_monotone)
open RationalDivision (multiply_rationalEq_congr)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalNaturalProducts (multiply_shuffle)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_natCode (M m : PTm n) :
    Γ ⊢[PRAAx] power (natCode M) m ≐ natCode (pw M m) := by
  ipra_induct m using [subst_power,subst_natCode]
  · exact (power_zero _).eqTrans (natCode_congr (pw_zero _).eqSymm)
  · ipra_step [ih] using [subst_power,subst_natCode]
    exact (power_succ _ _).eqTrans ((multiply_congr ih (.eqRefl _)).eqTrans
      ((natCode_multiply _ _).eqTrans (natCode_congr (pw_succ _ _).eqSymm)))

theorem scaled_det_square (M A m : PTm n) (int : Γ ⊢[PRAAx] integerMatrix A m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] rationalLE (natCode (pw M m*pw M m))
      (multiply (determinant (scaleMat (natCode M) A m m) m)
        (determinant (scaleMat (natCode M) A m m) m)) := by
  let k := pw M m
  have scale := determinant_scaleMat (Γ := Γ) (natCode M) A m
  have sq := (multiply_rationalEq_congr scale scale).eqTrans (multiply_shuffle _ _ _ _)
  have factor := (multiply_congr (power_natCode (Γ := Γ) M m) (power_natCode M m)).eqTrans
    (natCode_multiply k k)
  exact rationalLE_congr ((natCode_multiply _ _).eqTrans (natCode_congr (Common.mul_one_right _)))
    (sq.eqTrans (multiply_congr factor (.eqRefl _))).eqSymm
    (multiply_monotone _ _ _ (natCode_nonnegative (k*k)) (integer_det_square A m int nz))

#print axioms power_natCode
#print axioms scaled_det_square

end LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral

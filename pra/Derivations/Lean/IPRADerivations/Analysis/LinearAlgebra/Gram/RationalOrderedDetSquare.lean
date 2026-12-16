import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScaledIntegerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds

/-! # The squared determinant and its lower bound after scalar multiplication -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order natCode_represents natCode_multiply natCode_congr)
open PairedDiscriminants (magnitude)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_guard multiply_value)
open RationalSupMetric (denominatorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_sq)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one power_natCode)
open RationalDivision (multiply_rationalEq_congr)
open RationalLocalInversion (scaleMat determinant_scaleMat)
open RationalNaturalProducts (multiply_shuffle)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z m d : PTm n}

theorem integer_square_exact {x : PTm n} (den : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] multiply x x ≐ natCode (magnitude x * magnitude x) := by
  have sq : Γ ⊢[PRAAx] RationalArithmetic.represents (multiply x x)
      (ZT.ofNat (magnitude x * magnitude x)) one := by
    refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_
      ((congrMul den den).eqTrans (one_mul one)) (multiply_value x x)
    apply ZT.derive
    rw [magnitude, ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq]
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) sq (natCode_represents _)
    (le_refl one) (le_refl one)
  ipra_lc

theorem scaled_det_exact (M : PTm n) (int : Γ ⊢[PRAAx] integerMatrix Z m) :
    let D := pw M m * magnitude (determinant Z m)
    let X := determinant (scaleMat (natCode M) Z m m) m
    Γ ⊢[PRAAx] multiply X X ≐ natCode (D*D) := by
  let k := pw M m
  have base := integer_square_exact (determinant_denominator_one Z m int)
  have scale := determinant_scaleMat (Γ := Γ) (natCode M) Z m
  have sq := (multiply_rationalEq_congr scale scale).eqTrans (multiply_shuffle _ _ _ _)
  have factor := (multiply_congr (power_natCode (Γ := Γ) M m) (power_natCode M m)).eqTrans
    (natCode_multiply k k)
  exact sq.eqTrans ((multiply_congr factor base).eqTrans
    ((natCode_multiply _ _).eqTrans (natCode_congr (by ipra_ring))))

theorem scaled_det_floor (M : PTm n) (int : Γ ⊢[PRAAx] integerMatrix Z m)
    (floor : Γ ⊢[PRAAx] le d (magnitude (determinant Z m))) :
    Γ ⊢[PRAAx] rationalLE (natCode ((pw M m*d)*(pw M m*d)))
      (multiply (determinant (scaleMat (natCode M) Z m m) m)
        (determinant (scaleMat (natCode M) Z m m) m)) := by
  have bound := mul_le_mul_left (pw M m) floor
  exact rationalLE_congr (.eqRefl _) (scaled_det_exact M int).eqSymm
    (natCode_order _ _ (Common.mul_le_mul bound bound))

#print axioms scaled_det_exact
#print axioms scaled_det_floor

end LeanProofs.IPRA.Analysis.RationalMetricPairing

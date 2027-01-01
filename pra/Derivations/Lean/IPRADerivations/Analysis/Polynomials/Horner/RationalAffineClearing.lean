import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixDenominator
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.Horner.RationalAffineEvaluation
import IPRADerivations.Analysis.Polynomials.Products.RationalIntegerCoefficients

/-! # Clearing the coefficients of a Gaussian scalar on a rational power basis

For an integral row J, one common denominator of the two coordinates
of z clears every coefficient of Im(z) J + Re(z). This applies to the
displayed denominator even when the two fractions have been reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalConstantEvaluation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerScalars
  (integerEntries integer_entry_at subst_integerEntries integer_add integer_zero
    integer_multiply integer_natCode denominator_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianImaginaryBranch (interpolate)
open GaussianRationalHorner (represents subst_represents qmul)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalAlgebra (multiply_congr multiply_add multiply_associative)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed embed_congr embed_multiply exact_bound)
open RationalMatrixDenominator (integer_of_representation)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z J m D w i A H : PTm n}

def clearedAffine (z J m D : PTm n) := scaleRow (natCode D) (affine z J m) m

ipra_subst clearedAffine [subst_scaleRow,subst_natCode,subst_affine]

theorem clearedAffine_length (z J m D : PTm n) :
    Γ ⊢[PRAAx] length (clearedAffine z J m D) ≐ m := scaleRow_length _ _ _

theorem clearedAffine_value (z J D u : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value (clearedAffine z J m D) m u ≐
      qmul (embed (natCode D)) (interpolate z (value J m u)) :=
  (scaleRow_value (natCode D) (affine z J m) m u).eqTrans
    (qmul_congr (.eqRefl _) (affine_value z J u hm))

theorem clearedAffine_at (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] represents z w D) (hj : Γ ⊢[PRAAx] denominatorOf (entry J i) ≐ one) :
    Γ ⊢[PRAAx] denominatorOf (entry (clearedAffine z J m D) i) ≐ one := by
  have front := integer_of_representation hd hz.andE₁
  have back := integer_of_representation hd hz.andE₂
  have c : Γ ⊢[PRAAx] denominatorOf (multiply (natCode D) (entry (constantRow (fstT z) m) i)) ≐ one := by
    ipra_cases (constant_cases (fstT z) hi) as [e,e] with [front]
    · exact (denominator_congr (multiply_congr (.eqRefl _) e)).eqTrans
        (integer_multiply _ _ (integer_natCode _) integer_zero)
    · exact (denominator_congr (multiply_congr (.eqRefl _) e)).eqTrans front
  have t := (scaleRow_at (natCode D) (affine z J m) hi).eqTrans
    ((multiply_congr (.eqRefl _) (affine_at z J hi)).eqTrans (multiply_add _ _ _))
  exact (denominator_congr t).eqTrans (integer_add _ _
    ((denominator_congr (multiply_associative _ _ _).eqSymm).eqTrans
      (integer_multiply _ _ back hj)) c)

theorem clearedAffine_integer (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] represents z w D) (hj : Γ ⊢[PRAAx] integerEntries J m) :
    Γ ⊢[PRAAx] integerEntries (clearedAffine z J m D) m := by
  unfold integerEntries
  ipra_enter [hi] with [hd,hz,hj] using [subst_represents,subst_integerEntries,subst_clearedAffine]
  exact clearedAffine_at hi hd hz (integer_entry_at _ _ _ hj hi)

theorem clearedAffine_raw (z : PTm n) (hj : Γ ⊢[PRAAx] integerEntries J m) :
    Γ ⊢[PRAAx] integerEntries (clearedAffine z J m (rawDen z)) m :=
  clearedAffine_integer (raw_den_positive z) (raw_represents z) hj

theorem clearedAffine_bound (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z A D) (hj : Γ ⊢[PRAAx] bounded (embed (entry J i)) H one) :
    Γ ⊢[PRAAx] bounded (embed (entry (clearedAffine z J m D) i)) (A*H+A) one := by
  have cap : Γ ⊢[PRAAx] bounded (embed (natCode D)) D one :=
    bound_congr (.eqRefl _) (IntOrder.zabs_ofNat D) (.eqRefl _)
      (exact_bound (le_refl one) (natCode_represents D))
  have step := bounded_product_one_left hd cap (affine_bound hi hd hz hj)
  have e := (embed_congr (scaleRow_at (natCode D) (affine z J m) hi)).eqTrans
    (embed_multiply _ _)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hd (le_refl one) (le_of_eq_add (d := zero) (by ipra_ring)) step)

#print axioms subst_clearedAffine
#print axioms clearedAffine_length
#print axioms clearedAffine_value
#print axioms clearedAffine_at
#print axioms clearedAffine_integer
#print axioms clearedAffine_raw
#print axioms clearedAffine_bound

end LeanProofs.IPRA.Analysis.RationalConstantEvaluation

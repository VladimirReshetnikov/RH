import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSelectedMass
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStackVolume
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalAbsoluteEmbedding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # Bound the mass of a column using a dual metric box

Test the squared length of the column against the diagonal of the
inverse metric. The same radius bounds each coordinate in absolute
value, so the total mass is at most the number of rows times the radius. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 13700

namespace LeanProofs.IPRA.Analysis.RationalColumnMass

open_ipra
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalL1 (scalarAbs subst_scalarAbs)
open RationalArgmin (rationalLE transitive rationalLE_congr subst_rationalLE denominator_positive)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_symm)
open RationalFiniteSum (sum_monotone)
open RationalGaussianEmbedding (abs_embed)
open RationalMetricGraph (abs_le_of_square_le)
open RationalOrthogonalBasis (colVec colVec_at subst_colVec rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm ratInv subst_ratInv
  short_vector_coord_box_bound)
open RationalSumConstants (constantBody sum_constant term_constant)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B G m k j a i : PTm n}

def radius (m a : PTm n) := multiply (scalarAbs a) (fraction m one)

def fits (G B m j a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ rationalLE
    (multiply (quadForm (Syn.shift G) (colVec (Syn.shift B) (Syn.shift m) (Syn.shift j)) (Syn.shift m))
      (cell (ratInv (Syn.shift G) (Syn.shift m)) (var 0) (var 0)))
    (multiply (Syn.shift a) (Syn.shift a)))

ipra_subst radius
ipra_subst fits [Syn.shift_subst,Syn.subst_shift]

theorem fits_at (h : Γ ⊢[PRAAx] fits G B m j a) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (multiply (quadForm G (colVec B m j) m) (cell (ratInv G m) i i))
      (multiply a a) := by
  ipra_elim h at i with [hi] using [fits,subst_rationalLE,subst_multiply,subst_cell,
    subst_colVec,subst_ratInv,subst_quadForm]

theorem coordinate (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] fits G B m j a) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rationalLE (RationalFiniteSum.term body i (pairT B j)) (scalarAbs a) := by
  have p := short_vector_coord_box_bound G (colVec B m j) m i sym piv hi
  ipra_rw [colVec_at B m j i hi] at p using [subst_rationalLE,subst_multiply]
  have e := abs_le_of_square_le (transitive p (fits_at h hi))
  exact rationalLE_congr (body_at B j i).eqSymm (.eqRefl _)
    (rationalLE_of_rationalEq_left (rationalEq_symm (abs_embed _)) e)

theorem mass_box (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (h : Γ ⊢[PRAAx] fits G B m j a) :
    Γ ⊢[PRAAx] rationalLE (mass B m j) (radius m a) := by
  have wf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (scalarAbs a) :=
    RationalNormalForm.normalize_well_formed _ _ (denominator_positive a)
  refine rationalLE_congr (.eqRefl _) (sum_constant m _ wf) (sum_monotone _ constantBody m _ _ ?_)
  ipra_enter [hi] with [sym,piv,h] using [subst_symmetric,subst_positivePivots,subst_fits,subst_scalarAbs]
  rw [term_constant]
  exact coordinate sym piv h hi

#print axioms coordinate
#print axioms mass_box

end LeanProofs.IPRA.Analysis.RationalColumnMass

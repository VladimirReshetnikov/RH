import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHadamardCap
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeMaximum

/-! # The two bounds for an exceptional test family

A Gram matrix of width at most 2f with bounded diagonal uses the level term
of the maximum. A full pair with an upper bound on the determinant after clearing
the minor uses the other term. The diagonal bound includes width zero. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (peak)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left maximum_right)
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (comparison_of_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalAbsoluteProduct (le_abs)
open RationalDeterminantOrder (diagLe hadamard_cap)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalArithmetic (multiply)
open RationalBorderScale (border)
open RationalDivision (rationalEq_of_eq)
open private cancel_positive_rationalLE positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalArgmin (rationalLE eq_le transitive)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N f q c d a : PTm n}

theorem small_cap (c : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (width : Γ ⊢[PRAAx] le q (two*f))
    (value : Γ ⊢[PRAAx] rationalLE a (natCode (pw N q))) :
    Γ ⊢[PRAAx] rationalLE a (normalize (ZT.ofNat (pw (peak N f c d) two)) (pw d two)) := by
  refine transitive value ?_
  have den := pw_one_le hd two
  refine comparison_of_cleared _ _ _ _ _ _ (le_refl one) den
    (natCode_represents _) (normalize_preserves_value _ _ den) ?_
  have gain := mul_le_mul_left (pw d two) (pw_le_pw_exp hn width)
  exact le_trans gain (le_congr (by ipra_pow_eq) (Common.mul_one_right _).eqSymm
    (pw_le_pw two (maximum_right c (pw N f*d))))

theorem full_cap (N f : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (value : Γ ⊢[PRAAx] rationalLE (scalarAbs a) (normalize (ZT.ofNat (pw c two)) (pw d two))) :
    Γ ⊢[PRAAx] rationalLE a (normalize (ZT.ofNat (pw (peak N f c d) two)) (pw d two)) := by
  refine transitive (le_abs a) (transitive value ?_)
  have den := pw_one_le hd two
  exact comparison_of_cleared _ _ _ _ _ _ den den (normalize_preserves_value _ _ den)
    (normalize_preserves_value _ _ den) (le_congr (mul_comm _ _) (.eqRefl _)
      (mul_le_mul_right _ (pw_le_pw two (maximum_left c (pw N f*d)))))

/-- The full case keeps the minor on the left of a rational inequality.
In particular no division operation on the term norm is required. -/
def testFamily (U q N f c d : PTm n) :=
  (le q (two*f) ⋏ diagLe U (border N q) q) ⋎
  rationalLE (multiply (natCode (pw d two)) (scalarAbs (determinant U q))) (natCode (pw c two))

private theorem clear_fraction (x D : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] natCode x ≐ multiply (natCode D) (normalize (ZT.ofNat x) D) := by
  refine Prf.eqTrans ?_ (RationalNaturalFractions.scale_fraction D x D hd)
  refine Prf.eqTrans ?_ (normalize_integer _ (ZT.ofNat x) _ hd (by ipra_lc)).eqSymm
  exact normalize_integer _ _ _ (le_refl _) (by ipra_lc)

theorem test_cap {U : PTm n} (hn : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (su : Γ ⊢[PRAAx] symmetric U q) (pu : Γ ⊢[PRAAx] positivePivots U q)
    (data : Γ ⊢[PRAAx] testFamily U q N f c d) :
    Γ ⊢[PRAAx] rationalLE (determinant U q)
      (normalize (ZT.ofNat (pw (peak N f c d) two)) (pw d two)) := by
  unfold testFamily at data
  ipra_rcases data as ⟨width,diag⟩ | value with [hn,hd,su,pu]
  · exact small_cap c hn hd width (hadamard_cap su pu diag)
  have pos := pw_one_le hd two
  exact full_cap N f hd (cancel_positive_rationalLE (positive_natCode_of_pos _ pos)
    (transitive value (eq_le (rationalEq_of_eq (clear_fraction _ _ pos)))))

#print axioms test_cap

end LeanProofs.IPRA.Analysis.PairedDiscriminants

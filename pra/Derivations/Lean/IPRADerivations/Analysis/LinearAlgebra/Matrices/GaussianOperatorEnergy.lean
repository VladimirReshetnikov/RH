import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixAverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixPartsProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorEnergy
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionNorm

/-! # Squared operator bounds for Gaussian matrices

Realification doubles the sum of squared moduli on both sides of
a matrix product. Cancelling the common factor transfers a single
rational Gram bound to every Gaussian input, including a single
column measured by the unit-weight diagonal of its Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal (diagonalValue)
open private unit_norm_at from IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionNorm
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr add_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_refl add_zero_left)
open RationalFiniteSum (sum_ext sum_well_formed)
open RationalGaussianRealPart (rational_sum_zero)
open RationalGramPullback (metricGram_congr_matEq)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (matKron_id symmetric_matKron)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_mul_le hsNormSq_congr_matEq
  loewnerLe_scale_mono)
open RationalNaturalProducts (multiply_interchange)
open RationalNormalForm (normalize_fixed_point)
open RationalOrderLaws (cancel_positive_rationalLE)
open RationalPositiveDefiniteEquivalence (loewnerLe positivePivots_matKron posSemiDef_of_positivePivots)
open RationalRealification (doubleMetric energy_of_realify realify_mul)
open RationalRepresentationOrder (positive_natCode_of_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A m k q : PTm n}

/-- The Gram matrix of the realified operator is bounded by q times the identity. -/
def squaredGain (A m k q : PTm n) :=
  loewnerLe (metricGram (identityMat (m*two)) (realified A m k) (m*two) (k*two))
    (scaleMat q (identityMat (k*two)) (k*two) (k*two)) (k*two)

ipra_subst squaredGain

theorem squaredGain_mono {r : PTm n} (bound : Γ ⊢[PRAAx] squaredGain A m k q)
    (le : Γ ⊢[PRAAx] rationalLE q r) :
    Γ ⊢[PRAAx] squaredGain A m k r :=
  loewnerLe_trans bound (loewnerLe_scale_mono
    (posSemiDef_of_positivePivots _ _ (sym _) (pivots _)) le)

theorem realified_product (A V m k s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (realified A m k) (realified V k s) (m*two) (k*two) (s*two))
      (realified (rightMap A V m k s) m s) (m*two) (s*two) :=
  matEq_trans (realify_mul _ _ _ _ _ _ _)
    (matEq_symm (realified_of_parts (parts_product (coordinates _ _ _) (coordinates _ _ _))))

theorem realified_energy (A m s : PTm n) :
    Γ ⊢[PRAAx] hsNormSq (doubleMetric (identityMat m) m) (doubleMetric (identityMat s) s)
      (realified A m s) (m*two) (s*two) ≐ multiply (natCode two) (total A m s) :=
  (energy_of_realify (identityMat m) (sym s) (pivots s) (matEq_refl _ _ _)).eqTrans
    (multiply_congr (.eqRefl _) (energy_eq_total (coordinates A m s)))

theorem rightMap_total_le (V s : PTm n) (bound : Γ ⊢[PRAAx] squaredGain A m k q) :
    Γ ⊢[PRAAx] rationalLE (total (rightMap A V m k s) m s) (multiply q (total V k s)) := by
  have h := loewnerLe_congr_matEq
    (metricGram_congr_matEq (matEq_symm (matKron_id m two)) (matEq_refl _ _ _))
    (scaleMat_congr_matEq (rationalEq_refl q) (matEq_symm (matKron_id k two))) bound
  have sd (r : PTm n) := symmetric_matKron (Γ := Γ) _ _ _ _ (sym r) (sym two)
  have pd := positivePivots_matKron (Γ := Γ) _ _ _ _ (sym s) (pivots s) (sym two) (pivots two)
  have le := hsNormSq_mul_le (realified V k s) (sd m) (sd k) (sd s) pd h
  apply cancel_positive_rationalLE (positive_natCode_of_pos Common.one_le_two)
  exact rationalLE_congr
    ((hsNormSq_congr_matEq (realified_product A V m k s)).eqTrans (realified_energy _ _ _))
    ((multiply_congr (.eqRefl q) (realified_energy V k s)).eqTrans (multiply_interchange _ _ _)) le

theorem column_eq_diagonalValue (V k j : PTm n) :
    Γ ⊢[PRAAx] column V k j ≐ diagonalValue one V k zero j := by
  apply sum_ext
  ipra_enter [_hi]
  exact rationalEq_of_eq ((entry_at _ _ _).eqTrans (unit_norm_at _ _ _).eqSymm)

theorem total_one (V k : PTm n) :
    Γ ⊢[PRAAx] total V k one ≐ diagonalValue one V k zero zero := by
  refine (RationalFiniteSum.sum_succ columnBody zero (pairT V k)).eqTrans ?_
  exact ipra_chain [add_congr (rational_sum_zero _ _) (column_at V k zero),
    add_zero_left _, normalize_fixed_point _ (sum_well_formed _ _ _), column_eq_diagonalValue V k zero]

theorem rightMap_diagonal_le (V : PTm n) (bound : Γ ⊢[PRAAx] squaredGain A m k q) :
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (rightMap A V m k one) m zero zero)
      (multiply q (diagonalValue one V k zero zero)) :=
  rationalLE_congr (total_one _ _) (multiply_congr (.eqRefl q) (total_one V k))
    (rightMap_total_le V one bound)

#print axioms squaredGain_mono
#print axioms realified_product
#print axioms realified_energy
#print axioms rightMap_total_le
#print axioms column_eq_diagonalValue
#print axioms total_one
#print axioms rightMap_diagonal_le

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

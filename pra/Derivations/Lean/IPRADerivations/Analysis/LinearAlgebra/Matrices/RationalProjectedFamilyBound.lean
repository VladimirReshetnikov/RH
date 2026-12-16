import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRepeatedMass

/-! # A bound for an operator recurring up to isometry after a projection -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd matMul_zero_right)
open RationalMetricTraceInequalities (hsInner hsNormSq subst_hsInner subst_hsNormSq
  hsInner_congr_matEq hsInner_add_right hsInner_scale_right hsInner_symm)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero matTrace_congr_matEq matTrace_mul_cyclic)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data subst_weighted)
open RationalFiniteSum (sum subst_sum sum_succ sum_ext termwiseEq subst_term)
open private sum_zero_eq_scalarZero from
  IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalRowSpanGaussianEmbedding (column_body_at)
open GaussianRationalRowSpan (subst_columnData)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalDivision (multiply_rationalEq_congr)
open RationalSymmetricFactorization (symmetric_at)

open RationalSumAdditivity (sum_additive added_term)
open RationalFiniteSum (sum_monotone termwiseLE)
open RationalArgmin (subst_rationalLE)
open RationalMatrixTraceAndProjectors (diagSumBody inst2_diagSumBody)
open RationalProjectedEnergy (twice_inner)
open RationalEnergyComparison (cancel_add)
open RationalArithmetic (add)

open RationalNonnegativeFiniteSums (prefix_le)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalMetricTraceInequalities (hsNormSq_nonneg)
open RationalMatrixTraceAndProjectors (matTrace_well_formed)
open RationalArgmin (transitive eq_le)
open RationalSumConstants (term_constant sum_constant constantBody)
open RationalAlgebra (multiply_commutative)
open GaussianRationalSyntheticBounds (natCode)
open RationalEnergyComparison (cancel_scale)
open RationalNaturalProducts (multiply_interchange)
open GaussianRationalSyntheticBounds (natCode_nonnegative natCode_multiply)
open RationalArithmetic (multiply_monotone)
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry
  hsNormSq_congr_matEq hsNormSq_unitary_left)

def copies (Y U : PTm 2) (G A s J y u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    isMetricIsometry (Syn.shift G) (inst2 U (var 0) (Syn.shift u)) (Syn.shift s) ⋏
    matEq (inst2 Y (var 0) (Syn.shift y))
      (matMul (inst2 U (var 0) (Syn.shift u)) (Syn.shift A) (Syn.shift s) (Syn.shift s) (Syn.shift s))
        (Syn.shift s) (Syn.shift s))

ipra_subst copies [Syn.shift_subst,Syn.subst_shift]

theorem copies_at {Y U : PTm 2} {G A s J y u i : PTm n}
    (h : Γ ⊢[PRAAx] copies Y U G A s J y u) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] isMetricIsometry G (inst2 U i u) s ⋏
      matEq (inst2 Y i y) (matMul (inst2 U i u) A s s s) s s := by
  ipra_elim h at i with [hi] using [copies,subst_isMetricIsometry,subst_matEq,subst_matMul,subst_inst2]

theorem repeated_of_copies (H : PTm n) {Y U : PTm 2} {G A s J y u : PTm n}
    (h : Γ ⊢[PRAAx] copies Y U G A s J y u) :
    Γ ⊢[PRAAx] repeated Y G H A s J y := by
  unfold repeated
  ipra_enter [hi] with [h] using [subst_copies,subst_hsNormSq,subst_inst2]
  have r := copies_at h hi
  exact ((hsNormSq_congr_matEq r.andE₂).eqTrans (hsNormSq_unitary_left _ _ _ _ _ _ r.andE₁)).eqSymm

theorem repeated_bound {Y : PTm 2} {G H A s N J y d v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le J N)
    (r : Γ ⊢[PRAAx] repeated Y G H A s J y)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (mass Y G H s N y)) (natCode (J*v))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq G H A s s)) (natCode v) := by
  have total := repeated_mass gs gp hs hp hj r
  apply cancel_scale pos
  exact rationalLE_congr (multiply_interchange _ _ _) (natCode_multiply J v).eqSymm
    (transitive (multiply_monotone _ _ _ (natCode_nonnegative d) total) bound)

theorem projected_bound {X Y : PTm 2} {G H M A s N J x y d v : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (h : Γ ⊢[PRAAx] mixes X Y M s N x y)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] le J N)
    (r : Γ ⊢[PRAAx] repeated Y G H A s J y)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (mass X G H s N x)) (natCode (J*v))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq G H A s s)) (natCode v) := by
  have total := contraction gs gp hs hp sym idem h
  exact repeated_bound gs gp hs hp pos hj r
    (transitive (multiply_monotone _ _ _ (natCode_nonnegative d) total) bound)

#print axioms repeated_bound
#print axioms projected_bound
#print axioms repeated_of_copies

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies

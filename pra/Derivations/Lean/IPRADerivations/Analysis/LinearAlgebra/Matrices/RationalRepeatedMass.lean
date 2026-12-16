import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFamilyContraction

/-! # Repeated contributions to the squared mass of a family -/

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

def repeated (Y : PTm 2) (G H A s J y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    hsNormSq (Syn.shift G) (Syn.shift H) (Syn.shift A) (Syn.shift s) (Syn.shift s) ≐
      hsNormSq (Syn.shift G) (Syn.shift H) (inst2 Y (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift s))

ipra_subst repeated [Syn.shift_subst,Syn.subst_shift]

theorem repeated_at {Y : PTm 2} {G H A s J y i : PTm n}
    (h : Γ ⊢[PRAAx] repeated Y G H A s J y) (hi : Γ ⊢[PRAAx] lt i J) :
    Γ ⊢[PRAAx] hsNormSq G H A s s ≐ hsNormSq G H (inst2 Y i y) s s := by
  ipra_elim h at i with [hi] using [repeated,subst_hsNormSq,subst_inst2]

theorem mass_rows (Y : PTm 2) (N y : PTm n) {G H s : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s) :
    Γ ⊢[PRAAx] nonnegativeRows diagSumBody N (cross Y Y G H s N y y) := by
  unfold nonnegativeRows
  ipra_enter [hi] with [gs,gp,hs,hp] using [subst_symmetric,subst_positivePivots,subst_inst2,
    subst_cross]
  exact rationalLE_congr (.eqRefl _) (cross_at _ _ _ _ _ _ _ hi hi).eqSymm
    (hsNormSq_nonneg _ _ _ _ _ gs gp hs hp)

theorem repeated_mass {Y : PTm 2} {G H A s J N y : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hj : Γ ⊢[PRAAx] le J N) (h : Γ ⊢[PRAAx] repeated Y G H A s J y) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode J) (hsNormSq G H A s s)) (mass Y G H s N y) := by
  have wf : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (hsNormSq G H A s s) := matTrace_well_formed _ _
  have eq := (sum_constant J _ wf).eqTrans (multiply_commutative _ _)
  refine transitive ?_ (prefix_le _ J N _ hj (mass_rows Y N y gs gp hs hp))
  apply eq_le
  apply rationalEq_of_eq
  refine eq.eqSymm.eqTrans ?_
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hi] with [hj,h] using [subst_repeated,subst_hsNormSq,subst_rationalEq,subst_term,subst_cross]
  rw [term_constant]
  simp only [RationalFiniteSum.term,inst2_diagSumBody]
  have inside := lt_of_lt_of_le hi hj
  exact rationalEq_of_eq ((repeated_at h hi).eqTrans (cross_at _ _ _ _ _ _ _ inside inside).eqSymm)

#print axioms repeated_mass

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies

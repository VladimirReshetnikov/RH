import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNestedProjectors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankRestriction

/-! # Nested rational projectors from two seed tables

Project onto the columns of [U V] and of V. Redundant columns are
permitted in either table. Each projected dimension is at least the
rank of its own seeds, with equality for V. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockMatrices (hcatMat subst_hcatMat)
open RationalDivision (rationalEq_of_eq)
open RationalIdempotentBasis (rank trace)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedProjector selectedRank selected_projector fixes_selected
  rank_of_factor momentTest rank_of_moments)
open RationalLocalDefect (matEq_subMat matMul_subMat_cols)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricProjector)
open RationalMetricTraceInequalities (orthProjector)
open RationalOrthogonalBasis (orthProjector_absorb_right_of_left subMat_hcat_left subMat_hcat_right
  natCode_inj subst_absorbBasis subst_absorbRank)
open RationalPositiveDefiniteInverse (symmetric_of_matEq_transpose)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P U V m r s : PTm n}

def span (V m s : PTm n) := selectedProjector (identityMat m) V m s
def combined (U V m r s : PTm n) := span (hcatMat U V m r s) m (r+s)

ipra_subst span [selectedProjector,selectedRank,subst_metricProjector,subst_absorbBasis,
  subst_absorbRank,subst_identityMat]
ipra_subst combined [subst_span,subst_hcatMat]

theorem span_projector (V m s : PTm n) :
    Γ ⊢[PRAAx] orthProjector (identityMat m) (span V m s) m :=
  (selected_projector _ V m s (sym m) (pivots m)).andE₁

theorem span_symmetric (V m s : PTm n) :
    Γ ⊢[PRAAx] symmetric (span V m s) m := by
  have h := (span_projector (Γ := Γ) V m s).andE₂
  exact symmetric_of_matEq_transpose (matEq_trans (matEq_symm (matMul_id_right _ _ _))
    (matEq_trans (matEq_symm h) (matMul_id_left _ _ _)))

theorem span_rank (V m s : PTm n) :
    Γ ⊢[PRAAx] rank (span V m s) m ≐ selectedRank (identityMat m) V m s := by
  have h := selected_projector (Γ := Γ) _ V m s (sym m) (pivots m)
  exact natCode_inj (rationalEq_of_eq ((trace h.andE₁.andE₁).eqSymm.eqTrans h.andE₂.andE₁))

theorem nested_of_fixed (h : Γ ⊢[PRAAx] orthProjector (identityMat m) P m)
    (fix : Γ ⊢[PRAAx] matEq (matMul P V m m s) V m s) :
    Γ ⊢[PRAAx] nested P (span V m s) m := by
  have inner := span_projector (Γ := Γ) V m s
  have left := fixes_selected _ P V m s (sym m) (pivots m) fix
  exact .andI h.andE₁ (.andI inner.andE₁ (.andI left
    (orthProjector_absorb_right_of_left _ _ _ _ (sym m) (pivots m) h inner left)))

theorem fixes_blocks (fix : Γ ⊢[PRAAx] matEq (matMul P (hcatMat U V m r s) m m (r+s))
    (hcatMat U V m r s) m (r+s)) :
    Γ ⊢[PRAAx] matEq (matMul P U m m r) U m r ⋏ matEq (matMul P V m m s) V m s := by
  have rows := le_congr (Γ := Γ) (zero_add m).eqSymm (.eqRefl _) (le_refl _)
  have cols := le_congr (Γ := Γ) (zero_add r).eqSymm (.eqRefl _) (le_add_right r s)
  have u := subMat_hcat_left (Γ := Γ) U V m r s
  have v := subMat_hcat_right (Γ := Γ) U V m r s
  exact .andI
    (matEq_trans (matMul_congr_right P m m r (matEq_symm u))
      (matEq_trans (matMul_subMat_cols _ _ _ _ _ _ _ cols)
        (matEq_trans (matEq_subMat rows cols fix) u)))
    (matEq_trans (matMul_congr_right P m m s (matEq_symm v))
      (matEq_trans (matMul_subMat_cols _ _ _ _ _ _ _ (le_refl _))
        (matEq_trans (matEq_subMat rows (le_refl _) fix) v)))

theorem combined_fixes (U V m r s : PTm n) :
    let P := combined U V m r s
    Γ ⊢[PRAAx] matEq (matMul P U m m r) U m r ⋏ matEq (matMul P V m m s) V m s :=
  fixes_blocks (selected_projector _ (hcatMat U V m r s) m (r+s) (sym m) (pivots m)).andE₂.andE₂

theorem combined_nested (U V m r s : PTm n) :
    Γ ⊢[PRAAx] nested (combined U V m r s) (span V m s) m :=
  nested_of_fixed (span_projector _ _ _) (combined_fixes U V m r s).andE₂

theorem combined_rank (U V m r s : PTm n) :
    Γ ⊢[PRAAx] le (selectedRank (identityMat m) U m r) (rank (combined U V m r s) m) :=
  rank_of_factor (sym m) (pivots m) (combined_fixes U V m r s).andE₁

theorem ranks_of_moments {X Y a c : PTm n}
    (all : Γ ⊢[PRAAx] momentTest (identityMat m) U X m r a)
    (marked : Γ ⊢[PRAAx] momentTest (identityMat m) V Y m s c) :
    Γ ⊢[PRAAx] le a (rank (combined U V m r s) m) ⋏ le c (rank (span V m s) m) :=
  .andI (le_trans (rank_of_moments _ _ _ _ _ _ (sym m) (pivots m) all) (combined_rank _ _ _ _ _))
    (le_congr (.eqRefl _) (span_rank _ _ _).eqSymm
      (rank_of_moments _ _ _ _ _ _ (sym m) (pivots m) marked))

#print axioms span_symmetric
#print axioms combined_nested
#print axioms combined_rank
#print axioms ranks_of_moments

end LeanProofs.IPRA.Analysis.RationalTensorPower

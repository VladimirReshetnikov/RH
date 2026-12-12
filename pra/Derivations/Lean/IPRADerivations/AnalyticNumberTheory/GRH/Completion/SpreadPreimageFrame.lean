import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSuffixKernel
import IPRADerivations.Core.EvalTactics

/-! A rectangular frame inside the inverse image. The columns are the
suffixes of actual joint kernel vectors. The selected free rows form
an identity submatrix, hence the Gaussian pivot count is exactly the
number of columns, including when no coordinate is free. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPreimageFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowElimination (shape rowDot dotBody dot_body_at nullRows null_at subst_nullRows)
open GaussianRationalFiberVandermonde (table table_length table_lookup table_row_length subst_table)
open GaussianRationalRankNullityCriterion
  (rank rank_bound reader reader_at zeroVector zero_nonzero_absurd)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadPivotExtension (freeCount subst_freeCount)
open SpreadFreeSlots (index subst_index selected)
open SpreadSuffixKernel (vectorAt subst_vectorAt identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (A R M s : PTm n) := pairT A (pairT R (pairT M s))

private def body : PTm 3 :=
  let D := var 2
  let M := fstT (sndT (sndT D))
  let v := vectorAt (fstT D) (fstT (sndT D)) M (sndT (sndT (sndT D))) (var 1)
  entry v (M+var 0)

def frame (A R M s : PTm n) := table body s (freeCount A R M s) (data A R M s)

ipra_subst data
ipra_subst frame

theorem frame_shape (A R M s : PTm n) :
    Γ ⊢[PRAAx] shape (frame A R M s) s (freeCount A R M s) := by
  unfold frame
  refine .andI (table_length _ _ _ _) ?_
  ipra_enter [hr] using [subst_table,subst_data,subst_freeCount]
  exact table_row_length _ _ _ _ _ hr

theorem read (A R M s j i : PTm n)
    (hj : Γ ⊢[PRAAx] lt j s) (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s)) :
    Γ ⊢[PRAAx] cell (frame A R M s) j i ≐ entry (vectorAt A R M s i) (M+j) := by
  refine (table_lookup body s _ (data A R M s) j i hj hi).eqTrans ?_
  ipra_eval [body,data,subst_entry,subst_vectorAt]

private theorem delta_term (j k v : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalMatrixFiniteSums.deltaBody reader) k (pairT j v) ≐
      GaussianRationalHorner.qmul (GaussianRationalFiberVandermonde.delta j k) (entry v k) := by
  simpa only [reader_at] using GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) reader j k v

theorem coordinate (A R M s v i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s)) :
    Γ ⊢[PRAAx] rowDot (frame A R M s) (freeCount A R M s) v (index A R M s i) ≐
      recode (entry v i) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded dotBody (GaussianRationalMatrixFiniteSums.deltaBody reader)
    (freeCount A R M s) _ (pairT i v) ?_).eqTrans
    (by simpa only [GaussianRationalMatrixFiniteSums.deltaSum,reader_at] using GaussianRationalMatrixFiniteSums.sum_delta (Γ := Γ) reader _ i v hi)
  ipra_enter [hj] with [hi] using [subst_index,subst_frame,subst_freeCount]
  have e := (read _ _ _ _ _ _ (selected _ _ _ _ _ hi).andE₁ hj).eqTrans
    (identity _ _ _ _ _ _ hj hi)
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    (delta_term _ _ _).eqSymm)

theorem trivial_kernel (A R M s v : PTm n)
    (h : Γ ⊢[PRAAx] nullRows (frame A R M s) s (freeCount A R M s) v) :
    Γ ⊢[PRAAx] zeroVector v (freeCount A R M s) := by
  unfold zeroVector
  ipra_enter [hi] with [h] using [subst_frame,subst_freeCount,subst_nullRows]
  exact (coordinate _ _ _ _ _ _ hi).eqSymm.eqTrans
    (null_at _ _ _ _ _ h (selected _ _ _ _ _ hi).andE₁)

theorem full_rank (A R M s : PTm n) :
    Γ ⊢[PRAAx] rank (frame A R M s) s (freeCount A R M s) ≐ freeCount A R M s := by
  refine .orE (lt_or_eq_of_le (rank_bound _ _ _)) ?_ Prf.hyp0
  have bad := GaussianRationalAnnihilatorVector.vector_correct _ _ _
    (.andI (frame_shape (Γ := Γ) A R M s).wk Prf.hyp0)
  exact .botE _ (zero_nonzero_absurd _ _ (trivial_kernel _ _ _ _ _ bad.andE₂.andE₂)
    bad.andE₂.andE₁)

#print axioms full_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPreimageFrame

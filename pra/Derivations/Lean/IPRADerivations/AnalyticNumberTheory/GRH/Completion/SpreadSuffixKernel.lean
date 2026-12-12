import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFreeSlots

/-! Each counted free coordinate gives a joint kernel vector. Its
suffix is therefore in the preimage of the old span. Reading the
suffixes at the selected free coordinates gives the identity matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSuffixKernel

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalRowElimination (shape nullRows rowDot subst_shape)
open GaussianRationalRankNullityCriterion
  (finalMatrix finalHistory subst_finalMatrix subst_finalHistory)
open GaussianRationalFreeColumnVector
  (freeInput subst_freeInput vector subst_vector vector_length selected_entry free_entry
    pivot_row_dot_zero field_zero_row_dot)
open GaussianRationalAnnihilatorVector (reduced_pivot_profile reduced_unmarked_row)
open GaussianRationalEliminationTagProfile (row_column_found rowColumn)
open GaussianRationalPivotSearch (available available_cases available_unmarked)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open SpreadPivotExtension (freeCount)
open SpreadFreeSlots (index subst_index selected distinct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reduced (A R N i r : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R N)
    (hi : Γ ⊢[PRAAx] freeInput (finalHistory A R N) N i)
    (hr : Γ ⊢[PRAAx] lt r R) :
    Γ ⊢[PRAAx] rowDot (finalMatrix A R N) N
      (vector (finalMatrix A R N) (finalHistory A R N) N i) r ≐ qzero := by
  refine .orE (available_cases (finalHistory A R N) N r) ?_ ?_
  · have hit := row_column_found (Γ := (available (finalHistory A R N) N r ≐ zero) :: Γ)
      A R N N r Prf.hyp0
    exact pivot_row_dot_zero _ _ _ _ _ _ hi.wk
      (reduced_pivot_profile A R N r (rowColumn A R N N r) hA.wk hr.wk hit.andE₁ hit.andE₂.andE₁)
  · exact field_zero_row_dot _ _ _ _
      (reduced_unmarked_row A R N r hA.wk hr.wk (available_unmarked _ _ _ Prf.hyp0))

theorem kernel (A R N i : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R N)
    (hi : Γ ⊢[PRAAx] freeInput (finalHistory A R N) N i) :
    Γ ⊢[PRAAx] nullRows A R N (vector (finalMatrix A R N) (finalHistory A R N) N i) := by
  apply (GaussianRationalEliminationLoop.final_null_equivalence A R N _ hA).iffMpr
  unfold nullRows
  ipra_enter [hr] with [hA,hi] using [subst_finalHistory,subst_finalMatrix,
    subst_shape,subst_freeInput,subst_vector,GaussianRationalRowElimination.subst_rowDot]
  exact reduced _ _ _ _ _ hA hi hr

def vectorAt (A R M s i : PTm n) :=
  vector (finalMatrix A R (M+s)) (finalHistory A R (M+s)) (M+s) (M+index A R M s i)

ipra_subst vectorAt

theorem live (A R M s i : PTm n) (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s)) :
    Γ ⊢[PRAAx] freeInput (finalHistory A R (M+s)) (M+s) (M+index A R M s i) := by
  have h := selected _ _ _ _ _ hi
  refine .andI ?_ h.andE₂.andE₁
  ipra_le sl h.andE₁

theorem joint (A R M s i : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R (M+s)) (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s)) :
    Γ ⊢[PRAAx] (length (vectorAt A R M s i) ≐ M+s) ⋏ nullRows A R (M+s) (vectorAt A R M s i) :=
  .andI (vector_length _ _ _ _) (kernel _ _ _ _ hA (live _ _ _ _ _ hi))

theorem identity (A R M s i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (freeCount A R M s))
    (hj : Γ ⊢[PRAAx] lt j (freeCount A R M s)) :
    Γ ⊢[PRAAx] entry (vectorAt A R M s i) (M+index A R M s j) ≐ delta j i := by
  have h := live _ _ _ _ _ hj
  refine .orE (eq_or_ne j i) ?_ ?_
  · refine Prf.eqTrans ?_ (delta_equal _ _ Prf.hyp0).eqSymm
    ipra_rw [Prf.hyp0 (Γ := Γ) (φ := j ≐ i) (Ax := PRAAx)] using [subst_index]
    exact selected_entry _ _ _ _ (live _ _ _ _ _ hi.wk).andE₁
  · have ne := distinct A R M s j i hj.wk hi.wk Prf.hyp0
    exact (free_entry _ _ _ _ _ h.andE₁.wk (.impI (ne.wk.impE (add_left_cancel Prf.hyp0)))
      h.andE₂.wk).eqTrans (delta_unequal _ _ Prf.hyp0).eqSymm

#print axioms joint
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSuffixKernel

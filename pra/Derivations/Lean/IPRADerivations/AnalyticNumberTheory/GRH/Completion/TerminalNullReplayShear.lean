import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStart

/-! One pass uses the same pivot and the same coefficients at every precision. The packed row update depends only on the input field entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)
open HeckeColengthCarryPrefixCells
  (fixed_carry_shear_pivot_cell_at fixed_carry_shear_nonpivot_cell_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rows_pivot (p F S H g B h r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] fieldCell p F (addRows p F S H g B h r) r j ≐ fieldCell p F g r j := by
  unfold fieldCell addRows
  ipra_rw [fixed_carry_shear_pivot_cell_at _ _ _ _ _ _ _ hr hj] using [subst_packResidueVector]

theorem rows_other (p F S H g B h r i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (away : Γ ⊢[PRAAx] neg (i ≐ r)) :
    Γ ⊢[PRAAx] fieldCell p F (addRows p F S H g B h r) i j ≐
      WordField.plus p F (fieldCell p F g i j) (times p F (fieldCell p F B i r) (fieldCell p F g r j)) := by
  unfold fieldCell addRows
  ipra_rw [fixed_carry_shear_nonpivot_cell_at _ _ _ _ _ _ _ _ hr hi hj away] using [subst_packResidueVector]
  refine (pack_lift_add p F S H _ _ hp hF).eqTrans ?_
  exact WordField.congr_plus p F (.eqRefl _) (pack_product_lift p F S H _ _ hp hF)

theorem rows_same (p F S H g G B h r i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hr : Γ ⊢[PRAAx] lt r h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (same : Γ ⊢[PRAAx] sameFrame p F g G h) :
    Γ ⊢[PRAAx] fieldCell p F (addRows p F S H g B h r) i j ≐
      fieldCell p F (addRows p F S zero G B h r) i j := by
  have pivot := same_row_at _ _ _ _ _ _ _ (same_frame_row _ _ _ _ _ _ same hr) hj
  have row := same_row_at _ _ _ _ _ _ _ (same_frame_row _ _ _ _ _ _ same hi) hj
  ipra_cases (eq_or_ne i r) as [eq,away] with [hp,hF,hr,hi,hj,pivot,row]
  · ipra_rw [eq] using [subst_fieldCell]
    exact (rows_pivot _ _ _ _ _ _ _ _ _ hr hj).eqTrans
      (pivot.eqTrans (rows_pivot _ _ _ _ _ _ _ _ _ hr hj).eqSymm)
  · refine (rows_other _ _ _ _ _ _ _ _ _ _ hp hF hr hi hj away).eqTrans ?_
    refine .eqTrans ?_ (rows_other p F S zero G B h r i j hp hF hr hi hj away).eqSymm
    exact WordField.congr_plus p F row (times_congr p F (.eqRefl _) pivot)

#print axioms rows_pivot
#print axioms rows_other
#print axioms rows_same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

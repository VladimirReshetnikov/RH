import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagIntegral
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagSupport
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianCompletedVandermondeProduct

/-! # Changing the width of a flag coefficient table

Multiplication by a rectangular identity keeps the requested coefficient
columns and pads any positions beyond the original horizon with zeros.
Thus the same flag projection fixes every buffer, even a truncated one. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCompletedVandermondeProduct (deltaColumn right_delta_dot)
open GaussianIntegerCells (canonicalCells_of_integerRect)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalLagrangeCardinals (delta_unequal)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData sum_zero_of_terms zeroTerms)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianTranslatedNonconstant (recode recode_eq)
open SpreadCodedMatrixAlgebra (canonical_at)
open SpreadMatrixTrace (same row chain flip pre)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingPolynomialRows (coefficient_table_at coefficient_outside degree_le_list_horizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m t i j D d H : PTm n}

private theorem copy_column (A i : PTm n) (h : Γ ⊢[PRAAx] lt j m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] scalarDot A (GaussianRectangularIdentity.inclusion m t) m i j ≐ recode (cell A i j) := by
  apply right_delta_dot _ _ _ _ _ h
  unfold deltaColumn
  ipra_enter [hk] with [hj] using [GaussianRectangularIdentity.subst_inclusion]
  exact GaussianRectangularIdentity.lookup hk hj

private theorem zero_column (A i : PTm n) (h : Γ ⊢[PRAAx] le m j) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] scalarDot A (GaussianRectangularIdentity.inclusion m t) m i j ≐ qzero := by
  refine sum_zero_of_terms _ _ _ ?_
  unfold zeroTerms
  ipra_enter [hk] with [h,hj] using [subst_scalarData,GaussianRectangularIdentity.subst_inclusion,subst_qzero]
  have e := (GaussianRectangularIdentity.lookup hk hj).eqTrans
    (delta_unequal _ _ (Common.ne_of_lt (lt_of_lt_of_le hk h)))
  exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr (.eqRefl _) e,qmul_zero_right _]

theorem flag_buffer_factor_at (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (hj : Γ ⊢[PRAAx] lt j (succ H)) :
    let r := retainedFillingCount D d
    let m := succ (flagDegree D d)
    let J := GaussianRectangularIdentity.inclusion m (succ H)
    Γ ⊢[PRAAx] cell (flagBuffer D d H) i j ≐ cell (rightMap (flagTable D d) J r m (succ H)) i j := by
  dsimp only
  refine (coefficient_table_at (increasingPolynomials D d) (diagramRadix D d) d _ _ _ _
    hi (Order.le_of_lt_succ hj)).eqTrans (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm)
  ipra_cases lt_or_le (flagDegree D d) j as [out,inside] with [hi,hj]
  · have size := degree_le_list_horizon (increasingPolynomials D d) (diagramRadix D d) d _ i hi
    exact (coefficient_outside _ _ (lt_of_le_of_lt size out)).eqTrans (zero_column _ _ out hj).eqSymm
  · have live := Order.lt_succ_of_le inside
    have hc := canonical_at (canonicalCells_of_integerRect (flag_integer D d)) hi live
    exact ipra_chain [← coefficient_table_at (increasingPolynomials D d) (diagramRadix D d) d _ _ _ _ hi inside,
      ← recode_eq _ hc, ← copy_column _ _ live hj]

theorem flag_buffer_factor (D d H : PTm n) :
    let r := retainedFillingCount D d
    let m := succ (flagDegree D d)
    let J := GaussianRectangularIdentity.inclusion m (succ H)
    Γ ⊢[PRAAx] same (flagBuffer D d H) (rightMap (flagTable D d) J r m (succ H)) r (succ H) := by
  dsimp only [same,row]
  ipra_enter [hi,hj] using [subst_flagBuffer,subst_rightMap,subst_flagTable,subst_flagDegree,
    subst_retainedFillingCount,GaussianRectangularIdentity.subst_inclusion,subst_cell]
  exact flag_buffer_factor_at hi hj

theorem flag_buffer_fixed (D d H : PTm n) :
    let r := retainedFillingCount D d
    let B := flagBuffer D d H
    Γ ⊢[PRAAx] same (rightMap (flagProjection D d) B r r (succ H)) B r (succ H) := by
  have e := flag_buffer_factor (Γ := Γ) D d H
  exact chain (pre _ _ e) (chain (flag_fixes D d _ _) (flip e))

#print axioms flag_buffer_factor_at
#print axioms flag_buffer_factor
#print axioms flag_buffer_fixed

end LeanProofs.IPRA.Analysis.GaussianFillingAction

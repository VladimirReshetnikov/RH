import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceBasisUnit

/-! Read the individual products in the observed form.
The trace functional in row zero is evaluated on the
actual regular coefficient, independently of the extra cells. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr_parts subst_signed)
open GaussianRationalHorner (qmul qzero subst_qmul subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborSeries.Family.Regular (Structure forms count subst_count)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborPartMatrix (table subst_table)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborSeries.Family.Regular (constant subst_constant)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianScalarDeterminantLastRowProduct (cell_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open SpreadNeighborSeries.Family.Regular (entry)

def terms (A : Structure) (w : PTm 2) (D F : PTm 1) :=
  body (actual (family (forms A D F))) (weights (matrixProgram A w F))

theorem term_at (A : Structure) (w : PTm 2) (D F : PTm 1) (ℓ i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst1 D z)) (hj : Γ ⊢[PRAAx] lt j (inst1 D z))
    (hl : Γ ⊢[PRAAx] lt ℓ (inst1 F z)) :
    let f := inst1 F z
    Γ ⊢[PRAAx] inst2 (terms A w D F) ℓ (pos i j (pairT zero z)) ≐
      qmul (inst2 w ℓ z) (entry A (count f) f ℓ i j z) := by
  have e := (cell_congr (family_at (Γ := Γ) (forms A D F) ℓ zero z) (.eqRefl i) (.eqRefl j)).eqTrans
    (SpreadNeighborSeries.Family.Regular.cell_at A D F ℓ z i j hi hj)
  exact (SpreadNeighborObservation.body_at _ _ _ _ _ _).eqTrans
    ((qmul_congr (basis_weight A w F ℓ z hl) e).eqTrans (qmul_recode_left _ _))

def positiveRow (A : Structure) (w : PTm 2) (D F : PTm 1) (z : PTm n) :=
  rowMatrix (forms A D F) (matrixProgram A w F) zero (inst1 D z) (inst1 F z) z

ipra_subst positiveRow [subst_rowMatrix,subst_inst1]

theorem row_at (A : Structure) (w : PTm 2) (D F : PTm 1) (i j z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (inst1 D z)) (hj : Γ ⊢[PRAAx] lt j (inst1 D z)) :
    Γ ⊢[PRAAx] cell (positiveRow A w D F z) i j ≐
      sum (terms A w D F) (inst1 F z) (pos i j (pairT zero z)) :=
  read (compiled _ _ _ _ _) hi hj

#print axioms term_at
#print axioms row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation.Basis

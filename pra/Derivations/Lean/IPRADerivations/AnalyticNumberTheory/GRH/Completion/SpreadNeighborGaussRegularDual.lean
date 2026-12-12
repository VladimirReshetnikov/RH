import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussRegularTable

/-! The first m vectors identify all f·m coefficient
coordinates in their prescribed order. This is a consequence
of the unit multiplication rule and the two dimension bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SpreadNeighborPartMatrix (table subst_table at_cell)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborAdjugate (factor subst_factor)
open SpreadNeighborIntegral (integer integral subst_integer subst_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Regular

def fits (D F : PTm 1) (z : PTm n) :=
  let f := inst1 F z
  le one f ⋏ le (f*count f) (inst1 D z)

ipra_subst fits [subst_count]

theorem space {D F : PTm 1} {z : PTm n} (h : Γ ⊢[PRAAx] fits D F z) :
    Γ ⊢[PRAAx] le (count (inst1 F z)) (inst1 D z) :=
  le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h.andE₁)) h.andE₂

theorem positive {D F : PTm 1} {z : PTm n} (h : Γ ⊢[PRAAx] fits D F z) :
    Γ ⊢[PRAAx] le one (inst1 D z) :=
  le_trans (count_pos _) (space h)

theorem at_index (A : Structure) (D F : PTm 1) (z i j : PTm n)
    (h : Γ ⊢[PRAAx] fits D F z) (hj : Γ ⊢[PRAAx] lt j (inst1 F z*count (inst1 F z))) :
    let m := count (inst1 F z)
    Γ ⊢[PRAAx] cell (trace (forms A D F) (quo i m) z) (rem i m) j ≐
      signed (eqb (quo i m) (quo j m)*eqb (rem i m) (rem j m)) zero := by
  intro m
  have u : Γ ⊢[PRAAx] lt (rem i m) m := (div_mod_at (Common.pos_of_one_le (count_pos _))).andE₂
  exact (cell_at A D F _ _ _ _ (le_trans u (space h)) (le_trans hj h.andE₂)).eqTrans
    (first_entry A _ _ _ _ _ _ h.andE₁ u hj)

theorem row (A : Structure) (D F : PTm 1) (z i : PTm n)
    (h : Γ ⊢[PRAAx] fits D F z) :
    Γ ⊢[PRAAx] dualRow (forms A D F) (count (inst1 F z)) (inst1 F z) z i := by
  unfold dualRow
  ipra_enter [hj] with [h] using [subst_cell,subst_trace,subst_signed,subst_count,subst_fits,subst_inst1]
  exact at_index A D F _ _ _ h hj

theorem dual (A : Structure) (D F : PTm 1) (z : PTm n) (h : Γ ⊢[PRAAx] fits D F z) :
    Γ ⊢[PRAAx] dualCoordinates (forms A D F) (count (inst1 F z)) (inst1 F z) z := by
  unfold dualCoordinates
  ipra_enter [_hi] with [h] using [subst_dualRow,subst_count,subst_fits,subst_inst1]
  exact row A D F _ _ h

end Regular

#print axioms Regular.dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

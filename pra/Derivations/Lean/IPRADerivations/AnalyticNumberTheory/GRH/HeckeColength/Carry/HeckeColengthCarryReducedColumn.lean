import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthNormalizedColumn

/-!
# Read the full reduced column after the original carrying step
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryReducedColumn

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable scaled_carry_coordinate_reduced)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every column of the complete carrying table has the reduced
coordinates required by the next pivot search. -/
theorem scaled_carry_source_column_reduced (P C A a n c j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hj : Γ ⊢[PRAAx] lt j n) :
    let p := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn B n j) n) := by
  dsimp only; intro hp
  have hq' := hq.shift.shift; have hj' := hj.shift.shift; have hp' := hp.shift.shift
  refine .allI (.impI (.allI (.impI ?_)))
  simp [Fm.shift, Syn.shift] at hq' hj' hp' ⊢
  exact .andI (lt_congr (entry_congr (source_column_at _ _ _ _ Prf.hyp1) (.eqRefl (var 0))).eqSymm (.eqRefl _)
    (scaled_carry_coordinate_reduced _ _ _ _ _ _ _ _ _ hq'.wk.wk Prf.hyp1 hj'.wk.wk Prf.hyp0 hp'.wk.wk))
    (rem_one _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryReducedColumn

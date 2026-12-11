import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorScoreReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRationalDetectorCount
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! A single character score is bounded by its candidate's nonnegative
catalogue sum. Hence the same detector cutoff applies to all its entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCatalogueScoreEntry

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalFubini (rowBody row_entry)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalConvexSecants (nonnegative)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalNonnegativeFiniteSums (entry_le_sum)
open TwistThetaDetectorScoreReadback (matrixScoreRows matrix_score_at)
open TwistThetaRationalDetectorCount (detector unmarked_threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The literal character entry is dominated by the catalogue score
read by the rational detector at that candidate. -/
theorem entry_le_score (values : PTm 3) (chart : PTm 1) (i j L y x : PTm n)
    (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT L x) (hj : Γ ⊢[PRAAx] lt j L)
    (positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      nonnegative (inst3 values (Syn.shift i) (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalLE (inst3 values i j x) (inst2 (matrixScoreRows values chart) i y) := by
  let f := rowBody values
  let z := pairT i x
  have rows : Γ ⊢[PRAAx] nonnegativeRows f L z := by
    unfold nonnegativeRows
    ipra_enter [h] using [z, subst_pairT]
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    have e := row_entry (Γ := Δ) values (Syn.shift i) (var 0) (Syn.shift x)
    simpa only [f, rowBody, GaussianRationalFubini.row_body_at, nonnegative, Syn.shift, Δ] using
      rationalLE_congr (.eqRefl _) e.eqSymm (Prf.impE positive.allOpen.wk h)
  exact rationalLE_congr (row_entry values i j x) (matrix_score_at values chart i y L x read).eqSymm
    (entry_le_sum f j L z hj rows)

/-- At an unmarked positive candidate the half-scale bound for the
whole catalogue controls every character score individually. -/
theorem unmarked_entry_le (values : PTm 3) (chart R : PTm 1) (i j L y x : PTm n)
    (read : Γ ⊢[PRAAx] inst1 chart y ≐ pairT L x) (hj : Γ ⊢[PRAAx] lt j L)
    (positive : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶
      nonnegative (inst3 values (Syn.shift i) (var 0) (Syn.shift x))))
    (off : Γ ⊢[PRAAx] inst2 (detector (matrixScoreRows values chart) R) (succ i) y ≐ zero) :
    Γ ⊢[PRAAx] rationalLE (inst3 values i j x) (fraction (inst1 R y) two) :=
  transitive (entry_le_score values chart i j L y x read hj positive)
    (unmarked_threshold (matrixScoreRows values chart) R i y off)

#print axioms entry_le_score
#print axioms unmarked_entry_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCatalogueScoreEntry

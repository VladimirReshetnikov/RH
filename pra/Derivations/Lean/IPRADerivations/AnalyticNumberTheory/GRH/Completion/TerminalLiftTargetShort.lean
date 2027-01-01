import IPRADerivations.Analysis.LinearAlgebra.Fillings.FillingDegreeDyadic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRationalColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPairedBranch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetCount

/-! # Short integral generators at the final paired diagram

The marking search supplies an exact expansion into increasing polynomials.
The same diagram degree controls the generator entries and their images
under the selected filling, even if the expansion matrix has large entries. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 55000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open FillingCountBound (paired_heights diagram_heights_at_dimension degree_dyadic)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianFillingBlocks (tag)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianTranslatedNonconstant (recode_eq)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalIntegerTable (embedded)
open RationalRowSpanGaussianEmbedding (matrix)
open SpreadColumnBasis (integral_cells coefficients width horizon)
open SpreadColumnBasis.Short (heights marked_bound expanded expansion increasing increasing_small
  table_bound bounded_recode)
open SpreadOrthogonalProjector (product_canonical)
open TerminalDiagramRadix (diagramDegree diagramRadix marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalReferenceGram (count selected)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem target_heights :
    Γ ⊢[PRAAx] heights (pairedTarget s x t) (slots s x t) (targetDimension s x t) :=
  paired_heights tag _ _ (diagram_heights_at_dimension lowerProgram _ _ _ _ _
    (Common.le_pred_of_lt (last_room s x t)))

variable {R : PTm 1} (room : Γ ⊢[PRAAx] le (targetDimension s x t*targetDimension s x t*slots s x t) R)
include room

theorem target_power :
    Γ ⊢[PRAAx] le (pw (targetDimension s x t) (diagramDegree (pairedTarget s x t) (slots s x t)))
      (pw two R) :=
  le_trans (degree_dyadic (target_heights s x t)) (pw_le_pw_exp Common.one_le_two room)

theorem target_generator_bound (i j : PTm 1) :
    let D := pairedTarget s x t
    let d := slots s x t
    (Γ ⊢[PRAAx] lt i (count D d)) → (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] bounded (cell (matrix (SpreadColumnBasis.generators D d) (count D d) (width D d)) i j) (pw two R) one) := by
  intro D d hi hj
  have e := embedded (integral_cells D d) hi hj
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_recode _ _ _ (le_refl one) (bounded_radius_mono_one (target_power s x t room)
      (marked_bound D d _ i j (target_heights s x t) hi hj)))

theorem target_increasing_bound (i j : PTm 1) :
    let D := pairedTarget s x t
    let d := slots s x t
    (Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) → (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] bounded (cell (increasing D d) i j) (pw two R) one) := by
  intro D d hi hj
  have sm := increasing_small D d _ i (target_heights s x t) hi
  have size := marked_degree_eq D (increasingFillings D d) d _ i hi
  have cap := le_congr (.eqRefl _) (congrPw (.eqRefl _) size) (SpreadColumnBasis.Short.power _ _ _ sm)
  exact bounded_radius_mono_one (le_trans cap (target_power s x t room))
    (table_bound (increasingPolynomials D d) (diagramRadix D d) d _ (horizon D d) i j hi (Order.le_of_lt_succ hj))

theorem target_expanded_bound (i j : PTm 1) :
    let D := pairedTarget s x t
    let d := slots s x t
    (Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) → (Γ ⊢[PRAAx] lt j (width D d)) →
    (Γ ⊢[PRAAx] bounded (cell (expanded D d) i j) (pw two R) one) := by
  intro D d hi hj
  have e := (expansion D d i j (target_search s x t) hi hj).eqSymm.eqTrans
    (recode_eq _ (product_canonical (matrix (selected D d) _ (count D d))
      (coefficients D d) _ (count D d) _ _ _ hi hj))
  exact bound_congr e (.eqRefl _) (.eqRefl _)
    (bounded_recode _ _ _ (le_refl one) (target_increasing_bound s x t room i j hi hj))

#print axioms target_heights
#print axioms target_power
#print axioms target_generator_bound
#print axioms target_increasing_bound
#print axioms target_expanded_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

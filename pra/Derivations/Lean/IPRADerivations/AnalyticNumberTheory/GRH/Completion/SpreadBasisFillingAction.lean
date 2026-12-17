import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSubstitution
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingBounds

/-! Reduce the rank and entry tests on the full table of increasing
fillings to tests in the individual fibres of an occupied cell. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalSyntheticBounds (natCode)
open GaussianFillingAction (dimensions heightSum)
open RationalEmbeddedLength (entries subst_entries)
open RationalFullRankSolver (fullColumns)
open RationalFillingAction (action independent small action_full action_bounds)
open RationalIndependentColumns (columnCap)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram cell_filling_valid cell_dimension_at)
open SourceCoefficientReductionFibre (fibre_size_le)
open SourceCoefficientReductionPivotMember (heightTotal)
open TerminalBorderingColumns (columnCount input_column_count)
open TerminalFillingProductAction (retainedFillingCount fillingValid subst_fillingValid subst_dimension)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns profile)
open TerminalReferenceGram (count selected fits_of_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ : PTm n}

theorem fibre_dimensions (S q c : PTm n) :
    Γ ⊢[PRAAx] dimensions (cellDiagram S q c) (columns S) q := by
  unfold dimensions
  ipra_enter [hj] using [subst_columns,subst_cellDiagram,subst_dimension,
    LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]
  exact le_congr (cell_dimension_at _ _ _ _ hj).eqSymm (.eqRefl _) (fibre_size_le _ _ _)

variable (S q c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem occupied_valid :
    Γ ⊢[PRAAx] fillingValid (cellDiagram S q c) (columns S) := by
  have e : Γ ⊢[PRAAx] columnCount (profile S zero c) ≐ columns S := input_column_count _ _ _ _ _
  ipra_rw [e.eqSymm] using [subst_fillingValid,subst_cellDiagram]
  exact cell_filling_valid _ _ _ _ (fits_of_entry S q c zero hc ht)

theorem fibre_action (A J : PTm n) :
    let D := cellDiagram S q c
    let d := columns S
    let b := retainedFillingCount D d
    let E := action D A d
    (Γ ⊢[PRAAx] independent D A d) →
    (Γ ⊢[PRAAx] small D A d J) →
    (Γ ⊢[PRAAx] fullColumns E b b ⋏ entries E b b (pw (q * J) (heightTotal S c))) := by
  intro D d b E rank bound
  have hd := occupied_valid S q c hc ht
  refine .andI (action_full D A d hd rank) ?_
  have e : Γ ⊢[PRAAx] heightSum D d ≐ heightTotal S c :=
    Short.degree S q c hc (fits_of_entry S q c zero hc ht)
  ipra_rw [e.eqSymm] using [subst_entries]
  exact action_bounds D A d q J hd (fibre_dimensions S q c) bound

/-- Apply the class basis theorem directly to an action on the original
fibres. The large action and its archimedean bound are computed. -/
theorem short_of_fibre_action (A M J L r : PTm n) (hp : Γ ⊢[PRAAx] prime ℓ) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    let b := retainedFillingCount D d
    let E := action D A d
    let B := classBasis D d (onMarked D d E)
    let H := b*(pw (q * J) (heightTotal S c)*pw q (heightTotal S c))
    (Γ ⊢[PRAAx] independent D A d) →
    (Γ ⊢[PRAAx] small D A d J) →
    (Γ ⊢[PRAAx] substitutes D d E M) →
    (Γ ⊢[PRAAx] integralRect ℓ (matMul L E r b b) r b) →
    (Γ ⊢[PRAAx] fullColumns B k k ⋏ columnCap (metric D d) B k k (natCode (b*(H*H))) ⋏
      integralRect ℓ (matMul (matMul L (selected D d) r b k) B r k k) r k) := by
  intro D d k b E B H rank bound sub integral
  have h := fibre_action S q c hc ht A J rank bound
  exact short_of_substitution S q c E M hc ht _ L r hp sub h.andE₁ h.andE₂ integral

#print axioms fibre_action
#print axioms short_of_fibre_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

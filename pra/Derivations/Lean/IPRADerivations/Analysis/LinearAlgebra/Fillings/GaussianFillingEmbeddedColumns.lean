import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExtension
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-! # Only source coordinates matter on embedded fillings

The initial selectors for the new columns need only the target heights.
Every copied selector still fits the source dimension. Thus in the
rectangular action all input columns beyond these bounds are unused. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.GaussianFillingExtension

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.Table (sameCells subst_sameCells sameCells_at)
open GaussianFillingAction (dimensions subst_dimensions dimension_le height_le value factor_at
  matrix subst_matrix matrix_at increasing_valid)
open GaussianInitialSelectors (initial_in)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianTranslatedNonconstant (recode_congr)
open SpreadColumnBasis.Short (heights subst_heights)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at decoded_valid
  increasingFillings subst_increasingFillings)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at minorTable
  subst_minorTable minor_at)
open TerminalFillingProductAction (height dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D E M W B N t i P Q A C d m h : PTm n}

theorem extend_selection (valid : Γ ⊢[PRAAx] diagramRowValid D P (M*W))
    (src : Γ ⊢[PRAAx] dimensions D (M*W) N) (tgt : Γ ⊢[PRAAx] heights E (M*W) N)
    (align : Γ ⊢[PRAAx] aligned D E M W B) (ht : Γ ⊢[PRAAx] lt t (M*W)) :
    Γ ⊢[PRAAx] selectionIn (entry (extend E P (M*W) W B) t) (height (entry E t)) N := by
  ipra_cases (lt_or_le (rem t W) B) as [front,copy] with [valid,src,tgt,align,ht]
  · ipra_rw [initial_column E P ht front] using [subst_selectionIn]
    exact initial_in _ _ (height_le tgt ht)
  · have old := backward align ht copy
    ipra_rw [shifted_column E P ht copy,← old.andE₂.andE₁] using [subst_selectionIn]
    have inRange := diagram_row_at _ _ _ _ valid old.andE₁
    have bound := dimension_le src old.andE₁
    unfold selectionIn
    ipra_enter [hj] with [inRange,bound] using [subst_selectionIn,subst_dimension,subst_entry]
    exact lt_of_lt_of_le (selection_in_at inRange hj) bound

theorem embedded_selection (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (src : Γ ⊢[PRAAx] dimensions D (M*W) N) (tgt : Γ ⊢[PRAAx] heights E (M*W) N)
    (align : Γ ⊢[PRAAx] aligned D E M W B)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (M*W))) (ht : Γ ⊢[PRAAx] lt t (M*W)) :
    Γ ⊢[PRAAx] selectionIn (entry (entry (embedded D E M W B) i) t) (height (entry E t)) N := by
  ipra_rw [embedded_entry E B hi] using [subst_selectionIn,subst_entry]
  exact extend_selection (decoded_valid D _ i hd) src tgt align ht

/-- Agreement on the first N columns, with each matrix's own row bound. -/
def sameFirstColumns (E A C d N : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  sameCells (entry (Syn.shift A) (var 0)) (entry (Syn.shift C) (var 0))
    (dimension (entry (Syn.shift E) (var 0))) (Syn.shift N))

ipra_subst sameFirstColumns [subst_sameCells,subst_entry,subst_dimension]

theorem same_first_at (eq : Γ ⊢[PRAAx] sameFirstColumns E A C d N) (ht : Γ ⊢[PRAAx] lt t d) :
    Γ ⊢[PRAAx] sameCells (entry A t) (entry C t) (dimension (entry E t)) N := by
  ipra_elim eq at t with [ht] using [sameFirstColumns,subst_sameCells,subst_entry,subst_dimension]

theorem minor_first (eq : Γ ⊢[PRAAx] sameCells A C m N)
    (hp : Γ ⊢[PRAAx] selectionIn P h m) (hq : Γ ⊢[PRAAx] selectionIn Q h N) :
    Γ ⊢[PRAAx] scalarDet (minorTable A P Q m h) h ≐ scalarDet (minorTable C P Q m h) h := by
  have same : Γ ⊢[PRAAx] minorTable A P Q m h ≐ minorTable C P Q m h := by
    ipra_table_ext [hi,hj] with [eq,hp,hq] using [subst_sameCells,subst_selectionIn,subst_minorTable]
    have row := selection_in_at hp hi
    exact (minor_at _ _ _ _ _ _ _ hi hj row).eqTrans
      ((recode_congr (sameCells_at eq row (selection_in_at hq hj))).eqTrans
        (minor_at _ _ _ _ _ _ _ hi hj row).eqSymm)
  ipra_rw [same] using [subst_scalarDet]

theorem embedded_value_eq (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (src : Γ ⊢[PRAAx] dimensions D (M*W) N) (tgt : Γ ⊢[PRAAx] heights E (M*W) N)
    (align : Γ ⊢[PRAAx] aligned D E M W B) (eq : Γ ⊢[PRAAx] sameFirstColumns E A C (M*W) N)
    (hp : Γ ⊢[PRAAx] diagramRowValid E P (M*W))
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D (M*W))) :
    let Q := entry (embedded D E M W B) i
    Γ ⊢[PRAAx] value E A P Q (M*W) ≐ value E C P Q (M*W) := by
  dsimp only
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hd,src,tgt,align,eq,hp,hi] using [subst_fillingValid,subst_dimensions,
    subst_heights,subst_aligned,subst_sameFirstColumns,subst_diagramRowValid,
    subst_retainedFillingCount,subst_entry,subst_embedded]
  have e := minor_first (same_first_at eq ht) (diagram_row_at _ _ _ _ hp ht)
    (embedded_selection hd src tgt align hi ht)
  exact (factor_at _ _ _ _ _).eqTrans (e.eqTrans (factor_at _ _ _ _ _).eqSymm)

/-- Truncating each input matrix to N columns preserves the full rectangular action. -/
theorem embedded_matrix_eq (hd : Γ ⊢[PRAAx] fillingValid D (M*W))
    (he : Γ ⊢[PRAAx] fillingValid E (M*W))
    (src : Γ ⊢[PRAAx] dimensions D (M*W) N) (tgt : Γ ⊢[PRAAx] heights E (M*W) N)
    (align : Γ ⊢[PRAAx] aligned D E M W B) (eq : Γ ⊢[PRAAx] sameFirstColumns E A C (M*W) N) :
    let d := M*W
    let X := increasingFillings E d
    let Y := embedded D E M W B
    let r := retainedFillingCount E d
    let s := retainedFillingCount D d
    Γ ⊢[PRAAx] matrix E A d X Y r s ≐ matrix E C d X Y r s := by
  dsimp only
  ipra_table_ext [hi,hj] with [hd,he,src,tgt,align,eq] using [subst_fillingValid,subst_dimensions,
    subst_heights,subst_aligned,subst_sameFirstColumns,subst_matrix,subst_increasingFillings,
    subst_embedded,subst_retainedFillingCount]
  have e := embedded_value_eq hd src tgt align eq (increasing_valid _ _ he hi) hj
  exact (matrix_at _ _ _ _ _ hi hj).eqTrans (e.eqTrans (matrix_at _ _ _ _ _ hi hj).eqSymm)

#print axioms extend_selection
#print axioms embedded_selection
#print axioms subst_sameFirstColumns
#print axioms same_first_at
#print axioms minor_first
#print axioms embedded_value_eq
#print axioms embedded_matrix_eq

end LeanProofs.IPRA.Analysis.GaussianFillingExtension

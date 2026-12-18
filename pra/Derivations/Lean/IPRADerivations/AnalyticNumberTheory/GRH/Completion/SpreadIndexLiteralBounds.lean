import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSupplement

/-! # The same rational price for supplemental columns after reindexing -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open ColumnDictionary (suffix subst_suffix equalColumn subst_equalColumn)
open SpreadColumnBasis (lifted subst_lifted)
open SpreadNeighborRepeatedColumns (subst_copies)
open TerminalGeneratorReference (subst_referenceClasses)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_tableSize subst_columns)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE transitive subst_rationalLE)
open SpreadColumnBasis (classColumns subst_width)
open SpreadColumnBasis.Short (filled_upper column_bound)
open TerminalGeneratorSide (reference subst_reference)
open TerminalReferenceGram (count subst_count)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramMixedHadamard (auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceBook (S q l L c G : PTm n) :=
  let D := cellDiagram S q l
  let x := columns S
  let k := count D x
  let w := SpreadColumnBasis.width D x*c
  book L (classColumns D x c) k G c w

ipra_subst sourceBook [subst_book,classColumns,subst_copies,
  SpreadColumnBasis.subst_coefficients,subst_width,subst_count,subst_cellDiagram,subst_columns]

def sourcePacket (S q l L c G A B P v m : PTm n) :=
  let w := SpreadColumnBasis.width (cellDiagram S q l) (columns S)*c
  lifted A B P (sourceBook S q l L c G) c v m w

ipra_subst sourcePacket [subst_lifted,subst_sourceBook,subst_width,subst_cellDiagram,subst_columns]

variable {S q l L c G P v r W J Q d i M j : PTm n}

theorem dictionary_cap (X : PTm n) {t : PTm n}
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one G)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (labels : Γ ⊢[PRAAx] literalLabels W J L (succ (pw q (heightTotal S l))) d i)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let Y := reference (TerminalReferenceGram.selected D x) (family W Q c k v G X r) d i c b k v G X r
    (Γ ⊢[PRAAx] lt t w) →
    (Γ ⊢[PRAAx] equalColumn P (sourceBook S q l L c G) c j t) →
    (Γ ⊢[PRAAx] dictionaryTail W J P Q c k v G r) →
    (Γ ⊢[PRAAx] rationalLE (diagonalValue one Y (b*c) zero j) M) := by
  intro D x b k w Y pos col tail
  let s := SpreadColumnBasis.width D x
  let H := pw q (heightTotal S l)
  let T := TerminalGeneratorReference.referenceClasses (family W Q c k v G X r) d i c k v G X r
  have a := dictionary_match X labels tail (Common.one_le_succ _) hg (classes_fit S q l c hl ht) pos col late hj
  have small := column_bound S q l (rem t s) hl ht (slot_lt (k := s) (c := c) (t := t) pos)
  have test := filled_upper (TerminalReferenceGram.selected D x) T (SpreadColumnBasis.coefficients D x) c b k v s j t H
    a hj pos small
  exact transitive test pay

theorem dictionary_columns (X : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one G)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (labels : Γ ⊢[PRAAx] literalLabels W J L (succ (pw q (heightTotal S l))) d i) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let Y := reference (TerminalReferenceGram.selected D x) (family W Q c k v G X r) d i c b k v G X r
    (Γ ⊢[PRAAx] suffix P (sourceBook S q l L c G) c v r w) →
    (Γ ⊢[PRAAx] dictionaryTail W J P Q c k v G r) →
    (Γ ⊢[PRAAx] auxiliaryColumns one Y (b*c) v r zero M) := by
  dsimp only
  intro h tail
  ipra_enter [hj,late] with [hl,ht,hg,pay,labels,h,tail] using [subst_tableSize,subst_familyAt,subst_length,
    subst_suffix,subst_rationalLE,subst_shortPrice,subst_width,subst_cellDiagram,
    subst_columns,subst_retainedFillingCount,subst_reference,subst_family,subst_literalLabels,
    subst_dictionaryTail,subst_sourceBook,subst_count,subst_heightTotal,TerminalReferenceGram.subst_selected]
  have col := ColumnDictionary.at_suffix h hj late
  unfold ColumnDictionary.member at col
  ipra_obtain pick := col with [hl,ht,hg,pay,labels,tail,hj,late] using [subst_tableSize,subst_familyAt,
    subst_length,subst_rationalLE,subst_shortPrice,subst_width,subst_cellDiagram,subst_columns,
    subst_retainedFillingCount,subst_reference,subst_family,subst_literalLabels,subst_dictionaryTail,
    subst_sourceBook,subst_count,subst_heightTotal,TerminalReferenceGram.subst_selected,
    subst_equalColumn,subst_diagonalValue]
  exact dictionary_cap _ hl ht hg pay labels late hj pick.andE₁ pick.andE₂ tail

#print axioms dictionary_cap
#print axioms dictionary_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

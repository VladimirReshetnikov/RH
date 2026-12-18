import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSupplement

/-! # The same rational price for supplemental columns after reindexing -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open SpreadColumnBasis (lifted subst_lifted secondary secondary_column)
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

def sourcePacket (S q l L c G A B P v m : PTm n) :=
  let D := cellDiagram S q l
  let x := columns S
  let k := count D x
  let w := SpreadColumnBasis.width D x*c
  lifted A B P (book L (classColumns D x c) k G c w) c v m w

ipra_subst sourcePacket [subst_lifted,subst_book,classColumns,subst_copies,
  SpreadColumnBasis.subst_coefficients,subst_width,subst_count,subst_cellDiagram,subst_columns]

variable {S q l L c G A B P v m r W J Q d i M j : PTm n}

theorem dictionary_cap (X : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one G)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (labels : Γ ⊢[PRAAx] literalLabels W J L (succ (pw q (heightTotal S l))) d i)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let Y := reference (TerminalReferenceGram.selected D x) (family W Q c k v G X r) d i c b k v G X r
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] dictionaryTail W J (sourcePacket S q l L c G A B P v m) Q c k v G r) →
    (Γ ⊢[PRAAx] rationalLE (diagonalValue one Y (b*c) zero j) M) := by
  intro D x b k w Y h tail
  let s := SpreadColumnBasis.width D x
  let H := pw q (heightTotal S l)
  let T := TerminalGeneratorReference.referenceClasses (family W Q c k v G X r) d i c k v G X r
  have pos := (secondary_column A B v m w j h (le_congr e (.eqRefl _) late) hj).andE₂
  have a := dictionary_match X labels tail (Common.one_le_succ _) hg (classes_fit S q l c hl ht) h e late hj
  let t := secondary A B v m w j
  have small := column_bound S q l (rem t s) hl ht (slot_lt (k := s) (c := c) (t := t) pos)
  have test := filled_upper (TerminalReferenceGram.selected D x) T (SpreadColumnBasis.coefficients D x) c b k v s j t H
    a hj pos small
  exact transitive test pay

theorem dictionary_columns (X : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one G)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (labels : Γ ⊢[PRAAx] literalLabels W J L (succ (pw q (heightTotal S l))) d i) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let Y := reference (TerminalReferenceGram.selected D x) (family W Q c k v G X r) d i c b k v G X r
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] dictionaryTail W J (sourcePacket S q l L c G A B P v m) Q c k v G r) →
    (Γ ⊢[PRAAx] auxiliaryColumns one Y (b*c) v r zero M) := by
  dsimp only
  intro h tail
  ipra_enter [hj,late] with [hl,ht,hg,e,pay,labels,h,tail] using [subst_tableSize,subst_familyAt,subst_length,
    subst_rank,subst_transpose,subst_rationalLE,subst_shortPrice,subst_width,subst_cellDiagram,
    subst_columns,subst_retainedFillingCount,subst_reference,subst_family,subst_literalLabels,
    subst_dictionaryTail,subst_sourcePacket,subst_count,subst_heightTotal,TerminalReferenceGram.subst_selected]
  exact dictionary_cap _ hl ht hg e pay labels late hj h tail

#print axioms dictionary_cap
#print axioms dictionary_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

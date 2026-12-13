import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleClassBook
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortUpper
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide

/-! A rational cap for every literal column added after the primary rank. The cap is unchanged by the number of classes and the embedding label. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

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
open TerminalGeneratorSide (reference)
open TerminalReferenceGram (count subst_count)
open TerminalRowGramDiagonal (diagonalValue subst_diagonalValue)
open TerminalRowGramMixedHadamard (auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortPrice (S q l : PTm n) :=
  let b := retainedFillingCount (cellDiagram S q l) (columns S)
  let H := pw q (heightTotal S l)
  natCode (b*(H*H))

ipra_subst shortPrice [subst_natCode,subst_retainedFillingCount,subst_cellDiagram,subst_columns,subst_heightTotal]

def supplement (S q l F L u d i c G X A B P v m r : PTm n) :=
  let D := cellDiagram S q l
  let x := columns S
  let k := count D x
  let s := SpreadColumnBasis.width D x*c
  let N := succ (pw q (heightTotal S l))
  let W := pool F d (library L d N) u
  let Z := book L (classColumns D x c) k G c s
  let U := lifted A B P Z c v m s
  reference (TerminalReferenceGram.selected D x) (family W U c k v G X r) d i c (retainedFillingCount D x) k v G X r

ipra_subst supplement [reference,TerminalGeneratorFilling.subst_filled,subst_referenceClasses,subst_family,
  TerminalReferenceGram.subst_selected,subst_pool,subst_library,subst_book,subst_lifted,subst_retainedFillingCount,subst_columns,
  subst_cellDiagram,subst_heightTotal,subst_count,classColumns,subst_copies,SpreadColumnBasis.subst_coefficients,subst_width]

variable (S q l F L u d i c G X A B P v m r M : PTm n)

theorem supplemental_cap (j : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hi : Γ ⊢[PRAAx] lt i d) (hg : Γ ⊢[PRAAx] le one G)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (late : Γ ⊢[PRAAx] le r j) (hj : Γ ⊢[PRAAx] lt j v) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let w := SpreadColumnBasis.width D x*c
    let Y := supplement S q l F L u d i c G X A B P v m r
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] rationalLE (diagonalValue one Y (b*c) zero j) M) := by
  intro D x b w Y h
  let k := count D x
  let s := SpreadColumnBasis.width D x
  let H := pw q (heightTotal S l)
  let W := pool F d (library L d (succ H)) u
  let Z := book L (classColumns D x c) k G c w
  let U := lifted A B P Z c v m w
  let T := TerminalGeneratorReference.referenceClasses (family W U c k v G X r) d i c k v G X r
  have pos := (secondary_column A B v m w j h (le_congr e (.eqRefl _) late) hj).andE₂
  have a := supplemental_match F L (succ H) u d i c k G X A B P v m (SpreadColumnBasis.coefficients D x) s r j
    hi (Common.one_le_succ _) hg (classes_fit S q l c hl ht) h e late hj
  let t := secondary A B v m w j
  have small := column_bound S q l (rem t s) hl ht (slot_lt (k := s) (c := c) (t := t) pos)
  have test := filled_upper (TerminalReferenceGram.selected D x) T (SpreadColumnBasis.coefficients D x) c b k v s j t H
    a hj pos small
  exact transitive test pay

#print axioms supplemental_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

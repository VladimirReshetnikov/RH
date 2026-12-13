import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSupplement

/-! Charge just the primary determinant at each embedding. One scalar price pays for the entire family of supplemental columns. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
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
open TerminalRowGramPivotOrder (determinantValue subst_determinantValue)
open TerminalGeneratorSide (bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primaryCaps (F P d c b k v G X r U : PTm n) := Fm.all
  (lt (var 0) (Syn.shift d) ⟶ rationalLE (determinantValue one
    (reference (Syn.shift F) (Syn.shift P) (Syn.shift d) (var 0) (Syn.shift c)
      (Syn.shift b) (Syn.shift k) (Syn.shift v) (Syn.shift G) (Syn.shift X) (Syn.shift r))
    (Syn.shift b * Syn.shift c) (Syn.shift r) zero) (Syn.shift U))

private theorem combine (F P d c b k v G X r U M : PTm n)
    (primary : Γ ⊢[PRAAx] primaryCaps F P d c b k v G X r U)
    (aux : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift d) ⟶
      auxiliaryColumns one (reference (Syn.shift F) (Syn.shift P) (Syn.shift d) (var 0)
        (Syn.shift c) (Syn.shift b) (Syn.shift k) (Syn.shift v) (Syn.shift G) (Syn.shift X) (Syn.shift r))
        (Syn.shift b * Syn.shift c) (Syn.shift v) (Syn.shift r) zero (Syn.shift M))) :
    Γ ⊢[PRAAx] bounds F P d c b k v G X r U M := by
  ipra_enter [hi]
  exact .andI (primary.allOpen.wk.impE hi) (aux.allOpen.wk.impE hi)

variable (S q l F L u d c G X A B P v m r M : PTm n)

theorem supplemental_columns (i : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hi : Γ ⊢[PRAAx] lt i d) (hg : Γ ⊢[PRAAx] le one G)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let w := SpreadColumnBasis.width D x*c
    let Y := supplement S q l F L u d i c G X A B P v m r
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] auxiliaryColumns one Y (b*c) v r zero M) := by
  dsimp only
  intro h
  ipra_enter [hj,late] with [hl,ht,hi,hg,e,pay,h] using [subst_tableSize,subst_familyAt,subst_length,
    subst_rank,subst_transpose,subst_rationalLE,subst_shortPrice,subst_width,subst_cellDiagram,
    subst_columns,subst_retainedFillingCount,subst_supplement]
  ipra_scope j sh Δ shifting [S,q,l,F,L,u,d,i,c,G,X,A,B,P,v,m,r,M]
  exact supplemental_cap S' q' l' F' L' u' d' i' c' G' X' A' B' P' v' m' r' M' j hl ht hi hg e pay late hj h

theorem side_of_primary (U : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one G)
    (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M) :
    let D := cellDiagram S q l
    let x := columns S
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let N := succ (pw q (heightTotal S l))
    let W := pool F d (library L d N) u
    let Z := book L (classColumns D x c) k G c w
    let J := family W (lifted A B P Z c v m w) c k v G X r
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] primaryCaps (TerminalReferenceGram.selected D x) J d c b k v G X r U) →
    (Γ ⊢[PRAAx] bounds (TerminalReferenceGram.selected D x) J d c b k v G X r U M) := by
  dsimp only
  intro h primary
  refine combine _ _ _ _ _ _ _ _ _ _ _ _ primary ?_
  ipra_enter [hi] with [hl,ht,hg,e,pay,h] using [subst_tableSize,subst_familyAt,subst_length,
    subst_rank,subst_transpose,subst_rationalLE,subst_shortPrice,subst_width,subst_cellDiagram,
    subst_columns,subst_retainedFillingCount,TerminalReferenceGram.subst_selected,subst_family,subst_pool,subst_library,
    subst_lifted,subst_book,classColumns,subst_copies,SpreadColumnBasis.subst_coefficients,subst_count,subst_heightTotal]
  ipra_scope i sh Δ shifting [S,q,l,F,L,u,d,c,G,X,A,B,P,v,m,r,M]
  exact supplemental_columns S' q' l' F' L' u' d' c' G' X' A' B' P' v' m' r' M' i hl ht hi hg e pay h

#print axioms supplemental_columns
#print axioms side_of_primary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

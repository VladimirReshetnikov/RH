import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLiteralPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPolynomialPacket

/-! # Reduce the two polynomial tables to tests on the selected responses -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length stores extendByIdentity subst_length subst_stores subst_extendByIdentity)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open Pairing (expanded dictionary subst_expanded subst_dictionary)
open RationalArgmin (rationalLE subst_rationalLE)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open SourceCoefficientReductionPivotMember (heightTotal subst_heightTotal)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalGeneratorSide (reference subst_reference)
open TerminalLatticeSource (observed subst_observed)
open TerminalReferenceGram (count subst_count)
open TerminalRowGramMixedHadamard (auxiliaryColumns subst_auxiliaryColumns)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_tableSize subst_columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S q l L c G A B v m r U T d M : PTm n}

/-- Only the selected packet at column zero is read for each class. -/
def responses (E F U P d u c b k G X H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶ polynomialTests (Syn.shift E) (Syn.shift U) (Syn.shift P)
    (Syn.shift d) (Syn.shift c) (Syn.shift b) (Syn.shift k) (Syn.shift G) (Syn.shift X)
    (entry (observed (Syn.shift F) (Syn.shift d) (Syn.shift u)) (var 0)) (Syn.shift H))

ipra_subst responses [Syn.shift_subst,Syn.subst_shift,subst_polynomialTests,subst_entry,subst_observed]

theorem source_packets (F C u P X H : PTm n)
    (hl : Γ ⊢[PRAAx] lt l (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q l)))
    (hg : Γ ⊢[PRAAx] le one G) (e : Γ ⊢[PRAAx] r ≐ rank A v m)
    (pay : Γ ⊢[PRAAx] rationalLE (shortPrice S q l) M)
    (size : Γ ⊢[PRAAx] length U ≐ T) :
    let D := cellDiagram S q l
    let x := columns S
    let E := TerminalReferenceGram.selected D x
    let b := retainedFillingCount D x
    let k := count D x
    let w := SpreadColumnBasis.width D x*c
    let J := library L d (succ (pw q (heightTotal S l)))
    let V := expanded F C J d
    let Z := extendByIdentity (dictionary J) (length V) (succ T)
    let Q := sourcePacket S q l L c G A B P v m
    let R := reflectedPackets (pairT T zero) Z Q c v k G X r
    let test := fun Y => responses E F U Y d u c b k G X H
    let packet := fun Y => polynomialPacket E F U Y d u c b k v G X r H M
    (Γ ⊢[PRAAx] stores U zero V) →
    (Γ ⊢[PRAAx] rank (transpose B v w) w v ≐ v) →
    (Γ ⊢[PRAAx] test R ⋏ test Q) →
    (Γ ⊢[PRAAx] packet R ⋏ packet Q) := by
  intro D x E b k w J V Z Q R test packet stored h good
  let aux := fun Y => Fm.all (lt (var 0) (Syn.shift d) ⟶
    let W := pool (Syn.shift F) (Syn.shift d) (Syn.shift U) (Syn.shift u)
    let g := family W (Syn.shift Y) (Syn.shift c) (Syn.shift k) (Syn.shift v)
      (Syn.shift G) (Syn.shift X) (Syn.shift r)
    auxiliaryColumns one (reference (Syn.shift E) g (Syn.shift d) (var 0)
      (Syn.shift c) (Syn.shift b) (Syn.shift k) (Syn.shift v)
      (Syn.shift G) (Syn.shift X) (Syn.shift r))
      (Syn.shift b*Syn.shift c) (Syn.shift v) (Syn.shift r) zero (Syn.shift M))
  have both : Γ ⊢[PRAAx] aux R ⋏ aux Q := by
    refine .andI ?_ ?_
    all_goals
      unfold aux
      ipra_enter [hi] with [hl,ht,hg,e,pay,size,stored,h] using [R,Q,Z,V,J,w,k,b,E,x,D,
        subst_auxiliaryColumns,subst_reference,subst_family,subst_pool,subst_reflectedPackets,
        subst_sourcePacket,subst_length,subst_extendByIdentity,subst_dictionary,subst_expanded,
        subst_library,subst_heightTotal,subst_count,subst_retainedFillingCount,TerminalReferenceGram.subst_selected,
        subst_columns,subst_cellDiagram,subst_tableSize,subst_familyAt,subst_rank,subst_transpose,
        subst_rationalLE,subst_shortPrice,subst_stores,SpreadColumnBasis.subst_width]
      ipra_scope i sh Δ shifting [F,C,u,P,X]
      have a := paired_supplements F' C' u' P' X' hl ht hi hg e pay size stored h
    · exact a.andE₁
    · exact a.andE₂
  have join (Y : PTm n) (p : Γ ⊢[PRAAx] test Y) (a : Γ ⊢[PRAAx] aux Y) :
      Γ ⊢[PRAAx] packet Y := by
    ipra_enter [hi]
    exact .andI (p.allOpen.wk.impE hi) (a.allOpen.wk.impE hi)
  exact .andI (join R good.andE₁ both.andE₁) (join Q good.andE₂ both.andE₂)

#print axioms source_packets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

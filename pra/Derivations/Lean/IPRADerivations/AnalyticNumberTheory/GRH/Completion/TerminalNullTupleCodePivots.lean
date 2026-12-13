import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotFamily
import IPRADerivations.Foundations.RuntimePermutationWords

/-! At each site read the six inputs to the source family from a record.
The pivot list takes its local row number from the chosen word. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalSourceFamilyTable (subst_profile)
open TerminalDiagramRadix (subst_diagramRadix)
open TerminalBorderingColumns (subst_columnCount)
open SourceCoefficientReductionPivotIdentity (subst_pivotColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleRecord (diagram fibres shape rows level rank : PTm n) :=
  pairT (pairT diagram fibres) (pairT (pairT shape rows) (pairT level rank))
ipra_subst tupleRecord

def tupleFamily (R s : PTm n) : Family n :=
  let z := entry R s
  ⟨fstT (fstT z),sndT (fstT z),fstT (fstT (sndT z)),sndT (fstT (sndT z)),
   fstT (sndT (sndT z)),sndT (sndT (sndT z))⟩

theorem tuple_family_record (R s d f a b c r : PTm n)
    (eq : Γ ⊢[PRAAx] entry R s ≐ tupleRecord d f a b c r) :
    let t := tupleFamily R s
    Γ ⊢[PRAAx] t.diagram ≐ d ⋏ (t.fibres ≐ f ⋏ (t.shape ≐ a ⋏
      (t.rows ≐ b ⋏ (t.level ≐ c ⋏ t.rank ≐ r)))) := by
  dsimp only [tupleFamily]
  ipra_rw [eq]
  refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
  all_goals ipra_eval [tupleRecord]

def tuplePivotCell (D R v s : PTm n) :=
  entry (tupleFamily R s).pivots (digit D v s)
ipra_subst tuplePivotCell [tupleFamily,Family.pivots,Family.radix,Family.count,subst_pivotColumns,
  subst_diagramRadix,subst_columnCount,subst_profile,subst_entry,subst_digit]

def tuplePivotBody : PTm 2 :=
  tuplePivotCell (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def tuplePivots (Q D R v : PTm n) :=
  sequence tuplePivotBody Q (pairT D (pairT R v))
ipra_subst tuplePivots

theorem tuple_pivots_length (Q D R v : PTm n) :
    Γ ⊢[PRAAx] length (tuplePivots Q D R v) ≐ Q :=
  sequence_length _ _ _

theorem tuple_pivots_at (Q D R v s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (tuplePivots Q D R v) s ≐ entry (tupleFamily R s).pivots (digit D v s) := by
  refine (sequence_decode tuplePivotBody hs).eqTrans ?_
  change _ ⊢[PRAAx] _ ≐ tuplePivotCell D R v s
  ipra_eval [tuplePivotBody,subst_tuplePivotCell]

#print axioms tuple_family_record
#print axioms tuple_pivots_length
#print axioms tuple_pivots_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCodePivots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySum

/-! Realize all tuple rows as a sequence of sequences. The outer index
is the word. Every inner cell uses its own replayed directions and the
actual source family at the site. No validity hypothesis is needed to
form the table, so it also contains the padded words. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence
  sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalSourceFamilyTable (subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceRawFibreMarking (subst_rawFibreMarking)
open TerminalBorderingColumns (subst_columnCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tupleRowCell (p F S H m J U Y K A B E N r D R w s : PTm n) :=
  let f := tupleFamily R s
  let V := replayTable p F S H m J U Y K A B E N r s
  transportTerm p F S H V f.diagram f.marking f.fibres f.count f.size (digit D w s)
ipra_subst tupleRowCell [tupleFamily,Family.marking,Family.count,Family.members,Family.size,
  subst_replayTable,subst_transportTerm,subst_profile,subst_columnCount,subst_length,
  subst_familyAt,subst_rawFibreMarking,subst_digit,subst_entry]

def tupleRowData (p F S H m J U Y K A B E N r D R : PTm n) :=
  pairT (pairT H (pairT D R)) (networkData p F S m J U Y K A B E N r)
ipra_subst tupleRowData [subst_networkData]

def tupleRowBody : PTm 2 :=
  let h := fstT (sndT (var 1))
  let data := sndT (sndT (var 1))
  let z := fstT data
  let q := sndT data
  let p := fstT (fstT z)
  let b := sndT (fstT z)
  let c := fstT (sndT z)
  let e := fstT (sndT (sndT z))
  tupleRowCell (fstT p) (fstT (fstT q)) (sndT (fstT q)) (fstT h)
    (fstT (sndT q)) (sndT p) (sndT (sndT q)) (fstT b) (sndT b) (fstT c) (sndT c)
    (fstT e) (sndT e) (sndT (sndT (sndT z))) (fstT (sndT h)) (sndT (sndT h))
    (fstT (var 1)) (var 0)

theorem tuple_row_cell (p F S H m J U Y K A B E N r D R w s : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleRowBody s (pairT w (tupleRowData p F S H m J U Y K A B E N r D R)) ≐
      tupleRowCell p F S H m J U Y K A B E N r D R w s := by
  ipra_eval [tupleRowBody,tupleRowData,networkData,siteData,subst_tupleRowCell]

def tupleWordBody : PTm 2 :=
  sequence tupleRowBody (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def tupleRows (p F S H m J U Y K A B E N r Q D R : PTm n) :=
  sequence tupleWordBody (pw D Q) (pairT Q (tupleRowData p F S H m J U Y K A B E N r D R))
ipra_subst tupleRows [subst_tupleRowData]

theorem tuple_rows_length (p F S H m J U Y K A B E N r Q D R : PTm n) :
    Γ ⊢[PRAAx] length (tupleRows p F S H m J U Y K A B E N r Q D R) ≐ pw D Q :=
  sequence_length _ _ _

theorem tuple_word_at (p F S H m J U Y K A B E N r Q D R w : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw D Q)) :
    Γ ⊢[PRAAx] entry (tupleRows p F S H m J U Y K A B E N r Q D R) w ≐
      sequence tupleRowBody Q (pairT w (tupleRowData p F S H m J U Y K A B E N r D R)) := by
  refine (sequence_decode tupleWordBody hw).eqTrans ?_
  ipra_eval [tupleWordBody,subst_sequence]

theorem tuple_rows_at (p F S H m J U Y K A B E N r Q D R w s : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (pw D Q)) (hs : Γ ⊢[PRAAx] lt s Q) :
    let f := tupleFamily R s
    let V := replayTable p F S H m J U Y K A B E N r s
    Γ ⊢[PRAAx] entry (entry (tupleRows p F S H m J U Y K A B E N r Q D R) w) s ≐
      transportTerm p F S H V f.diagram f.marking f.fibres f.count f.size (digit D w s) :=
  (entry_congr (tuple_word_at p F S H m J U Y K A B E N r Q D R w hw) (.eqRefl s)).eqTrans
    ((sequence_decode tupleRowBody hs).eqTrans
      (tuple_row_cell p F S H m J U Y K A B E N r D R w s))

#print axioms tuple_row_cell
#print axioms tuple_rows_length
#print axioms tuple_word_at
#print axioms tuple_rows_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

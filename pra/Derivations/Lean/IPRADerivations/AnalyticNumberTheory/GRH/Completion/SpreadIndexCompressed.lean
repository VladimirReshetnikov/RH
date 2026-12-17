import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResiduePadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexProgramChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexResidueGram

/-! # Short stacks for the same determinant action

Reduce each entry first. This leaves room to multiply the table by a
change of basis of degree d even if the input already used degree 2d. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open RationalScalarRows (compressedTable)
open TerminalCorrectedGram (Data)
open TerminalIndexResidues (gram_actions)
open TerminalIndexSplit (changed)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalMonicResidues (compressed_cell compressed_entries)

def shortened (a : Data n) (A d : PTm n) :=
  compressedTable a.modulus a.degree A a.rowCount a.columnCount a.entryDegree d

theorem compressed_action (a : Data n) (A B d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ d+d) :
    Γ ⊢[PRAAx] same (action a.F (twisted a (shortened a A d) (shortened a B d) d).D a.degree)
      (action a.F (changed a A B).D a.degree) a.degree :=
  gram_actions a _ _ A B hm (compressed_entries _ _ A _ _ _ _ hm hd hw)
    (compressed_entries _ _ B _ _ _ _ hm hd hw)

#print axioms compressed_entries
#print axioms compressed_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

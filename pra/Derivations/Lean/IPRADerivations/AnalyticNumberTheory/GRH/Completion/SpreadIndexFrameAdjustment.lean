import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalMonicResiduePadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFrameVolume

/-! # Prescribe the volume before forming the family

Apply the determinant correction to the right frame and reduce it
to the original degree bound. Padding preserves the resulting entry
congruences, leaving both later changes of coordinates available. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (values_length)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalScalarRows (compressedTable)
open TerminalCorrectedGram (Data)
open TerminalIndexResidues (entries gram_actions)
open TerminalIndexSplit (paired rightChange right_tables table_determinants volume_of_product)
open private with_volume self_entries from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjusted

export RationalMonicResidues (padded_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameAdjusted (a : Data n) (Q d : PTm n) :=
  compressedTable a.modulus a.degree (adjusted a Q d) a.rowCount a.columnCount (d+d) d

theorem adjusted_frame_entries (a : Data n) (Q d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ (d+d)+(d+d)) :
    Γ ⊢[PRAAx] entries a.F a.degree (full (frameAdjusted a Q d) d a.rowCount a.columnCount)
      (pad (adjusted a Q d) (d+d) a.rowCount a.columnCount) a.entryDegree a.rowCount a.columnCount := by
  ipra_rw [hw]
  exact padded_entries hm (compressed_entries _ _ _ _ _ _ _ hm hd (.eqRefl _))

theorem frame_adjustment (a : Data n) (P Q d : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] le a.degree (succ d)) (hw : Γ ⊢[PRAAx] a.entryDegree ≐ (d+d)+(d+d))
    (hl : Γ ⊢[PRAAx] le one a.columnCount) :
    Γ ⊢[PRAAx] paired a.F (frameGram a P (frameAdjusted a Q d) d).D (frameGram a P Q d).D a.Z a.degree := by
  let V := volumeTable a.Z a.degree d a.columnCount
  let U := full P d a.rowCount a.columnCount
  let T := pad (adjusted a Q d) (d+d) a.rowCount a.columnCount
  have e : Γ ⊢[PRAAx] rightChange (full Q d a.rowCount a.columnCount) T
      a.entryDegree a.rowCount a.columnCount V d := by
    ipra_rw [hw]
    exact frame_right _ _ _ _ _
  have h := table_determinants _ _ _ _ _ _ _ (right_tables U _ _ _ _ _ _ _ e)
  have g := gram_actions a U _ U T hm (self_entries _ _ _ _ _ _) (adjusted_frame_entries a Q d hm hd hw)
  exact TerminalIndexedMatrix.trans g
    (volume_of_product (frameGram a P Q d) U T (scalarRows a.Z a.degree) (pred a.degree) hm
      ((values_length _ _ _).eqTrans (Common.pos_of_one_le hm)) (trace_residue a.F a.degree a.volume hm)
      (with_volume _ _ _ _ _ _ hd hl h))

#print axioms adjusted_frame_entries
#print axioms frame_adjustment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

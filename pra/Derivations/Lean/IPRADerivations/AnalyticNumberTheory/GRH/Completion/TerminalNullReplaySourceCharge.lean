import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceDeterminant

/-! Scale every direction vector by the natural charge of its site,
height and selected row. The direction ordinal does not affect this charge. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_coordinates)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open MinorSubst (slotSite slotHeight slot_indices subst_slotSite subst_slotHeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def charge (C N i : PTm n) :=
  cell (entry C (slotSite N i)) (slotHeight N i) (MinorSubst.slotRow N i)
ipra_subst charge [MinorSubst.subst_slotRow]

def chargeBody : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  scalarVector (fstT u) (sndT u)
    (charge (fstT (fstT v)) (sndT (fstT v)) (var 0))
    (entry (sndT v) (var 0))

def charged (q F C N Q w : PTm n) :=
  sequence chargeBody (slotCount Q N) (pairT (pairT q F) (pairT (pairT C N) w))
ipra_subst charged

theorem charge_at (q F C N Q w i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) :
    Γ ⊢[PRAAx] entry (charged q F C N Q w) i ≐
      scalarVector q F (charge C N i) (entry w i) := by
  refine (sequence_decode chargeBody hi).eqTrans ?_
  ipra_eval [chargeBody,subst_scalarVector,subst_charge,subst_entry]

theorem charged_slot (q F C N Q w s h k b : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h N)
    (hk : Γ ⊢[PRAAx] lt k h) (hb : Γ ⊢[PRAAx] lt b N) :
    let i := columnSlot N s h k b
    Γ ⊢[PRAAx] scaledCoordinates q F (cell (entry C s) h b)
      (entry w i) (entry (charged q F C N Q w) i) := by
  dsimp only
  refine from_scalar _ _ _ _ _ ((charge_at _ _ _ _ _ _ _
    (column_slot_lt _ _ _ _ _ _ hs hh hk hb)).eqTrans ?_)
  have idx := slot_indices N s h k b hh hk hb
  unfold charge
  ipra_rw [idx.andE₁,idx.andE₂.andE₁,idx.andE₂.andE₂.andE₂] using
    [subst_scalarVector,subst_cell,subst_entry]

#print axioms charge_at
#print axioms charged_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

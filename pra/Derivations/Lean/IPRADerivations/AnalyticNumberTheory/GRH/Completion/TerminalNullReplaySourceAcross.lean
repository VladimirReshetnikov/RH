import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceCharge

/-! Transpose the evaluated direction matrix to use one charge per
column, with exactly the row labels of the substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open MinorSubst (evaluation subst_evaluation evaluation_at)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def across (w N s V : PTm n) :=
  transpose (evaluation w (slotMatrix N s V) (sndT V)) (sndT V) (sndT V)
ipra_subst across

theorem across_cell (w N s V j k : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] cell (across w N s V) k j ≐
      entry w (columnSlot N s (sndT V) k (entry (fstT V) j)) := by
  exact (transpose_lookup _ _ _ _ _ hk hj).eqTrans ((evaluation_at _ _ _ _ _ hj hk).eqTrans
    (entry_congr (.eqRefl _) (slot_cell N s V j k hj hk)))

theorem scale_rewrite (q F a b X Y Z W : PTm n)
    (ha : Γ ⊢[PRAAx] a ≐ b) (hx : Γ ⊢[PRAAx] X ≐ Z) (hy : Γ ⊢[PRAAx] Y ≐ W)
    (hs : Γ ⊢[PRAAx] scaledCoordinates q F b Z W) :
    Γ ⊢[PRAAx] scaledCoordinates q F a X Y := by
  ipra_rw [ha,hx,hy] using [subst_scaledCoordinates]
  exact hs

theorem charged_cell (q F C N Q w s V j k : PTm n)
    (slot : Γ ⊢[PRAAx] slotRecord Q N s V)
    (hj : Γ ⊢[PRAAx] lt j (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] scaledCoordinates q F (inst2 MinorSubst.weightBody j (pairT (entry C s) V))
      (cell (across w N s V) k j) (cell (across (charged q F C N Q w) N s V) k j) := by
  have hb : Γ ⊢[PRAAx] lt (entry (fstT V) j) N := by
    ipra_elim slot.andE₂.andE₂ at j with [hj] using [labelRange,subst_entry]
  exact scale_rewrite _ _ _ _ _ _ _ _ (MinorSubst.weight_at (entry C s) V j)
    (across_cell w N s V j k hj hk) (across_cell (charged q F C N Q w) N s V j k hj hk)
    (charged_slot q F C N Q w s (sndT V) k (entry (fstT V) j) slot.andE₁ slot.andE₂.andE₁ hk hb)

theorem charged_across (q F C N Q w s V : PTm n)
    (slot : Γ ⊢[PRAAx] slotRecord Q N s V) :
    Γ ⊢[PRAAx] scaledColumns MinorSubst.weightBody q F (pairT (entry C s) V)
      (across w N s V) (across (charged q F C N Q w) N s V) (sndT V) := by
  unfold scaledColumns scaledColumn
  ipra_enter [hj,hk] with [slot] using [subst_across,subst_charged,subst_scaledCoordinates,
    subst_cell,subst_slotRecord,subst_inst2,subst_entry]
  exact charged_cell _ _ _ _ _ _ _ _ _ _ slot hj hk

#print axioms across_cell
#print axioms scale_rewrite
#print axioms charged_cell
#print axioms charged_across

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

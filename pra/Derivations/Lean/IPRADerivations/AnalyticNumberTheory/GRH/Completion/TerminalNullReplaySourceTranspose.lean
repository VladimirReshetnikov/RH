import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceAssignment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTranspose

/-! The assigned slot matrix is exactly the transpose of the product
with the selected source inputs. This uses the unprojected vector at each slot. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open MinorSubst (evaluation subst_evaluation evaluation_at)
open TerminalFillingKronecker (labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def direction (p F S H W x Q N m s V : PTm n) :=
  evaluation (assignment p F S H W x Q N m) (slotMatrix N s V) (sndT V)
ipra_subst direction

theorem direction_at (p F S H W x Q N m s V j k : PTm n)
    (slot : Γ ⊢[PRAAx] slotRecord Q N s V)
    (hj : Γ ⊢[PRAAx] lt j (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    let h := sndT V
    Γ ⊢[PRAAx] cell (direction p F S H W x Q N m s V) j k ≐
      dot p F S H (cell W s h) x N m s (entry (fstT V) j) k := by
  have hb : Γ ⊢[PRAAx] lt (entry (fstT V) j) N := by
    ipra_elim slot.andE₂.andE₂ at j with [hj] using [labelRange,subst_entry]
  refine (evaluation_at _ _ _ _ _ hj hk).eqTrans ?_
  exact (entry_congr (.eqRefl _) (slot_cell N s V j k hj hk)).eqTrans
    (assignment_slot _ _ _ _ _ _ _ _ _ _ _ _ _ slot.andE₁ slot.andE₂.andE₁ hk hb)

theorem transposed_block (p F S H W x Q N m s V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (slot : Γ ⊢[PRAAx] slotRecord Q N s V) :
    let h := sndT V
    Γ ⊢[PRAAx] transposed (direction p F S H W x Q N m s V)
      (block p F S H (cell W s h) x N m s (fstT V) h) h := by
  dsimp only
  unfold transposed transposedRow
  ipra_enter [hj,hk] with [hp,slot] using [subst_direction,subst_block,
    Fermat.subst_prime,subst_slotRecord,subst_cell]
  exact (direction_at _ _ _ _ _ _ _ _ _ _ _ _ _ slot hj hk).eqTrans
    (block_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp hk hj).eqSymm

#print axioms direction_at
#print axioms transposed_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

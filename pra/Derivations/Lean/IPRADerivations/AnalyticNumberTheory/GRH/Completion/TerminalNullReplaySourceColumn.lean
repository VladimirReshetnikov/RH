import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceTranspose

/-! Evaluate any direction label matrix at the shared replayed assignment.
The complete vector determinant equals the unprojected raw source minor. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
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

def column (p F S H w V : PTm n) :=
  liftDet p F S H (evaluation w (fstT V) (sndT V)) (sndT V)
ipra_subst column

def minor (p F S H U x N m s V : PTm n) :=
  liftDet p F S H (block p F S H (entry U s) x N m s (fstT V) (sndT V)) (sndT V)
ipra_subst minor

theorem column_slot (p F S H W x Q N m T V d j : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    let w := assignment p F S H W x Q N m
    let z := entry V j
    Γ ⊢[PRAAx] column p F S H w (entry (slotFilling N T V d) j) ≐
      liftDet p F S H (direction p F S H W x Q N m (entry T j) z) (sndT z) := by
  intro w z
  have e := slot_column N T V d j hj
  unfold column
  ipra_rw [e.fstE,e.sndE] using [subst_liftDet,subst_evaluation]

theorem direction_det (p F S H m J U M K A B E N r Q s V x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (slot : Γ ⊢[PRAAx] slotRecord Q N s V) :
    let W := tables p F S H m J U M K A B E N r Q
    Γ ⊢[PRAAx] liftDet p F S H (direction p F S H W x Q N m s V) (sndT V) ≐
      minor p F S H U x N m s V := by
  intro W
  exact (lift_det_transpose p F S H _ _ _ hp hF (transposed_block p F S H W x Q N m s V hp slot)).eqTrans
    (tables_block p F S H m J U M K A B E N r Q s (sndT V) x (fstT V) hp hF slot.andE₁
      (le_of_lt slot.andE₂.andE₁))

#print axioms column_slot
#print axioms direction_det

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

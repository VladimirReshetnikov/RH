import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayDeterminant

/-! Use the same tested forms, edge prices and pivot schedule at each height. The new basis has determinant one at the working precision and preserves every square determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthMonicResidueRepack
  (packResidueVector subst_packResidueVector pack_residue_vector_lt pack_residue_vector_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthCarryPrefix (fixedCarryShearPrefix subst_fixedCarryShearPrefix)
open HeckeColengthPivotMatrix (pivotMatrix subst_pivotMatrix)
open HeckeColengthResidueMatrixIdentity (residueIdentity subst_residueIdentity)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def replayBasis (p F S H Y h L B : PTm n) :=
  replay p F S H (formTable (packet p F S) Y h L) h (succ h*L) (flatten h L B) (succ h*L)
ipra_subst replayBasis

def Site.replayAt (s : Site n) (p F S H m J N h : PTm n) :=
  replayBasis p F S H (s.tests p F S m h) h s.edges (s.fees p J N h)

def Site.replayedRows (s : Site n) (p F S H m J N h : PTm n) :=
  liftMatrix p F S H (s.replayAt p F S H m J N h) s.raw h h m

variable (s : Site n) (p F S H m J N h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)

include hp hF

theorem Site.replay_det (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] liftDet p F S H (s.replayAt p F S H m J N h) h ≐ unit (liftPacket p F S H) :=
  (replay_determinants p F S H (formTable (packet p F S) (s.tests p F S m h) h s.edges) h
    (succ h*s.edges) (flatten h s.edges (s.fees p J N h)) (succ h*s.edges) zero hp hF hh).andE₁

theorem Site.replay_action (X : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] liftDet p F S H (liftMatrix p F S H (s.replayAt p F S H m J N h) X h h h) h ≐
      liftDet p F S H X h :=
  (replay_determinants p F S H (formTable (packet p F S) (s.tests p F S m h) h s.edges) h
    (succ h*s.edges) (flatten h s.edges (s.fees p J N h)) (succ h*s.edges) X hp hF hh).andE₂

theorem Site.replay_reduce (i : PTm n) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] sameRow p F (s.replayedRows p F S H m J N h) (s.directions p F S m J N h) i m :=
  replay_matrix p F S H _ (s.basisAt p F S m J N h) s.raw h m i hp hF hi
    (replay_frame p F S H _ _ _ _ _ hp hF (lt_of_le_of_lt (zero_le _) hi))

#print axioms Site.replay_det
#print axioms Site.replay_action
#print axioms Site.replay_reduce

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayReduction

/-! Replay the field elimination schedule in the lifted monic ring. At every step the original field computation supplies the pivot and all multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def schedulePivot (p F S A h m B k : PTm n) :=
  let z := run p F S A h m B k
  selected p F S (fstT z) A h m k (sndT z)
ipra_subst schedulePivot

def scheduleForm (p F S A h m B k : PTm n) :=
  form (packet p F S) (tensor p F) (fstT (run p F S A h m B k)) A h m k
ipra_subst scheduleForm

def scheduleMatrix (p F S A h m B k : PTm n) :=
  fieldShear p F S (scheduleForm p F S A h m B k) (schedulePivot p F S A h m B k) h
ipra_subst scheduleMatrix

def replayStep (p F S H A h m B k g : PTm n) :=
  addRows p F S H g (scheduleMatrix p F S A h m B k) h (schedulePivot p F S A h m B k)
ipra_subst replayStep

private def params (p F S H A h m B : PTm n) :=
  pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT A h) (pairT m B))
ipra_subst params

private def initial : PTm 1 :=
  let a := fstT (var 0)
  residueIdentity (liftPacket (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a)))
    (sndT (fstT (sndT (var 0))))

private def step : PTm 3 :=
  let a := fstT (var 2)
  let b := sndT (var 2)
  replayStep (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT (fstT b)) (sndT (fstT b)) (fstT (sndT b)) (sndT (sndT b)) (var 0) (var 1)

def replay (p F S H A h m B k : PTm n) :=
  ap2 (rec2 initial step) k (params p F S H A h m B)
ipra_subst replay

theorem schedule_pivot_lt (p F S A h m B k : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] lt (schedulePivot p F S A h m B k) h :=
  selected_lt _ _ _ _ _ _ _ _ _ hh

theorem replay_zero (p F S H A h m B : PTm n) :
    Γ ⊢[PRAAx] replay p F S H A h m B zero ≐ residueIdentity (liftPacket p F S H) h := by
  refine (rec2_zero initial step (params p F S H A h m B)).eqTrans ?_
  ipra_eval [initial,params,subst_residueIdentity,subst_liftPacket]

theorem replay_succ (p F S H A h m B k : PTm n) :
    Γ ⊢[PRAAx] replay p F S H A h m B (succ k) ≐
      replayStep p F S H A h m B k (replay p F S H A h m B k) := by
  refine (rec2_succ initial step k (params p F S H A h m B)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 step k (replay p F S H A h m B k) (params p F S H A h m B) ≐ _
  ipra_eval [step,params,subst_replayStep]

theorem scheduled_run (p F S A h m B k : PTm n) :
    Γ ⊢[PRAAx] fstT (run p F S A h m B (succ k)) ≐
      shear (packet p F S) (tensor p F) (scheduleForm p F S A h m B k) (schedulePivot p F S A h m B k)
        (fstT (run p F S A h m B k)) h :=
  (congrFst (run_succ p F S A h m B k)).eqTrans (fst_pair _ _)

#print axioms schedule_pivot_lt
#print axioms replay_zero
#print axioms replay_succ
#print axioms scheduled_run

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

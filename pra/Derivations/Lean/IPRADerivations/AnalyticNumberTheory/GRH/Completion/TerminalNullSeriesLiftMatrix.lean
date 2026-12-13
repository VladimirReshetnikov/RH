import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftRealized

/-! Tabulate a primitive recursive function of two indices. The
first index here is the coupling label and the second its degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def matrixEntry (f : PTm 3) : PTm 2 :=
  inst3 f (fstT (var 1)) (var 0) (sndT (var 1))

private def matrixRow (f : PTm 3) : PTm 2 :=
  sequence (matrixEntry f) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

def directionTable (f : PTm 3) (m N x : PTm n) :=
  sequence (matrixRow f) m (pairT (succ N) x)
ipra_subst directionTable

theorem direction_table_at (f : PTm 3) (m N x d k : PTm n)
    (hd : Γ ⊢[PRAAx] lt d m) (hk : Γ ⊢[PRAAx] lt k (succ N)) :
    Γ ⊢[PRAAx] tableItem (directionTable f m N x) d k ≐ inst3 f d k x := by
  have eq : Γ ⊢[PRAAx] entry (directionTable f m N x) d ≐
      sequence (matrixEntry f) (succ N) (pairT d x) := by
    refine (sequence_decode _ hd).eqTrans ?_
    unfold matrixRow
    rw [inst2]
    simp only [subst_sequence,subst_fstT,subst_sndT,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    ipra_rw [fst_pair,snd_pair] using [subst_sequence,subst_pairT]
  refine (entry_congr eq (.eqRefl _)).eqTrans ((sequence_decode _ hk).eqTrans ?_)
  unfold matrixEntry
  rw [inst2]
  simp only [subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]

def twoShifts (x : PTm 1) := Syn.shift (Syn.shift x)

theorem read_two_shifts (x d k : PTm 1) : Syn.subst ![d,k,var 0] (twoShifts x) = x := by
  simp only [twoShifts,Syn.shift,Syn.subst_subst]
  have e : (fun i : Fin 1 => Syn.subst (fun i : Fin 2 => Syn.subst ![d,k,var 0]
      (var i.succ)) (var i.succ)) = var := by
    funext i
    fin_cases i
    simp [Syn.subst_var]
  rw [e,Syn.subst_id]

#print axioms direction_table_at
#print axioms read_two_shifts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

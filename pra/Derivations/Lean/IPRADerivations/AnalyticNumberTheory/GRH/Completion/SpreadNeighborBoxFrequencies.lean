import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxCongruence
import IPRADerivations.Foundations.FirstNonzeroSum
import IPRADerivations.Analysis.Trigonometry.Cyclic.FiniteFourier.TorusAverage

/-! A word contributes one frequency for each quadratic trace
constraint. We use the unreduced natural representative of the
difference. Every missed system gives an explicit nonzero
frequency, including when the modulus is composite. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

open_ipra
open LeanProofs.IPRA.Foundations.FirstNonzeroSum (firstMiss found)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborSquareShell (trace subst_trace)
open SpreadNeighborTest (difference)
open SpreadNeighborShellCheck (matched)
open TerminalVacuumTorusCycles (trivialFrequencies)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def packing (N R D w x : PTm n) := pairT (pairT (pairT N R) (pairT D w)) x

def channel (T V : PTm 2) (N R D w j x : PTm n) :=
  quadratic (trace T j x) N R D w + pred D * residue (inst2 V j x) D

def channelBody (T V : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  let a := fstT z
  let b := sndT z
  channel T V (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (sndT (var 1))

def frequencies (T V : PTm 2) (M N R D w x : PTm n) :=
  sequence (channelBody T V) M (packing N R D w x)

ipra_subst packing
ipra_subst channel [subst_quadratic,subst_trace,subst_residue]
ipra_subst frequencies [subst_packing]

variable {M j : PTm n}

theorem frequency_at (T V : PTm 2) (N R D w x : PTm n) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] entry (frequencies T V M N R D w x) j ≐ channel T V N R D w j x := by
  refine (sequence_decode (channelBody T V) hj).eqTrans ?_
  ipra_eval [channelBody,packing,subst_channel]

theorem silent (T V : PTm 2) (M N R D w x : PTm n) (hd : Γ ⊢[PRAAx] le two D)
    (h : Γ ⊢[PRAAx] ap2 (sumF (residueBody T V)) M (packing N R D w x) ≐ zero) :
    Γ ⊢[PRAAx] trivialFrequencies D M (frequencies T V M N R D w x) := by
  ipra_enter [hj] with [h,hd] using [subst_frequencies,subst_packing,subst_entry]
  have e := (residue_body_at T V _ _ _ _ _ _).eqSymm.eqTrans (sum_zero_elim _ h hj)
  exact (congrAp2 remF (frequency_at T V _ _ _ _ _ hj) (.eqRefl _)).eqTrans
    (difference hd (Common.eq_of_eqb_compl_zero e))

theorem heard (T V : PTm 2) (M N R D w x : PTm n) (hd : Γ ⊢[PRAAx] le two D)
    (h : Γ ⊢[PRAAx] neg (ap2 (sumF (residueBody T V)) M (packing N R D w x) ≐ zero)) :
    let k := firstMiss (residueBody T V) M (packing N R D w x)
    Γ ⊢[PRAAx] lt k M ⋏ le one (rem (entry (frequencies T V M N R D w x) k) D) := by
  intro k
  have u := found _ _ _ h
  have e := frequency_at T V N R D w x u.andE₁
  refine .andI u.andE₁ (le_congr (.eqRefl _) (congrAp2 remF e (.eqRefl _)).eqSymm ?_)
  refine .orE (zero_or_succ (rem (channel T V N R D w k x) D)) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
  exact .botE _ (u.andE₂.wk.impE ((residue_body_at T V _ _ _ _ _ _).eqTrans
    (matched (SpreadNeighborTest.restore hd.wk Prf.hyp0))))

#print axioms silent
#print axioms heard

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBox

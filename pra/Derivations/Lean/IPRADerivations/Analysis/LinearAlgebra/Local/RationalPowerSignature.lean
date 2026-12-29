import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerTraceResidue
import IPRADerivations.Foundations.ConstantRadixPacking

/-! # Finite signatures of power traces

Store the residues of tr(X), …, tr(Xᴺ) as the N digits of
one natural number. A common entrywise precision suffices for
all the digits. No lower bound on the residue characteristic
in terms of N is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_digit packed_lt packed_same
  subst_packed)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalPrimeDivisibility (scalarResidue scalar_residue_lt subst_scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B m i N : PTm n}

def traceDigit (p k m A i : PTm n) :=
  scalarResidue p k (matTrace (power A m (succ i)) m)

ipra_subst traceDigit [subst_scalarResidue,subst_matTrace,subst_power]

private def digitProgram : PTm 2 :=
  let z := sndT (var 1)
  traceDigit (fstT (var 1)) (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0)

def traceSignature (p k m N A : PTm n) :=
  packed digitProgram N (pairT p (pairT k (pairT m A))) (pw p k)

ipra_subst traceSignature [subst_packed,subst_pairT,subst_ap2]

private theorem digitProgram_at (p k m A i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitProgram i (pairT p (pairT k (pairT m A))) ≐ traceDigit p k m A i := by
  ipra_eval! [digitProgram,subst_traceDigit]

private theorem digitProgram_lt (k m N A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 digitProgram (var 0) (Syn.shift (pairT p (pairT k (pairT m A))))) (Syn.shift (pw p k))) := by
  ipra_enter [_i] with [hp] using [subst_prime,subst_pairT,subst_ap2]
  exact lt_congr (digitProgram_at _ _ _ _ _).eqSymm (.eqRefl _) (scalar_residue_lt _ _ _ hp)

theorem traceSignature_lt (k m N A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (traceSignature p k m N A) (pw (pw p k) N) :=
  packed_lt _ _ _ _ (digitProgram_lt k m N A hp)

theorem traceSignature_at (k m A : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rem (quo (traceSignature p k m N A) (pw (pw p k) i)) (pw p k) ≐ traceDigit p k m A i :=
  (packed_digit _ _ _ _ _ (digitProgram_lt k m N A hp) hi).eqTrans (digitProgram_at _ _ _ _ _)

theorem traceDigit_eq (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B) :
    Γ ⊢[PRAAx] traceDigit p k m A i ≐ traceDigit p k m B i :=
  ipra_chain [← traceSignature_at k m A hp hi, congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _),
    traceSignature_at k m B hp hi]

theorem traceSignature_ext (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    traceDigit (Syn.shift p) (Syn.shift k) (Syn.shift m) (Syn.shift A) (var 0) ≐
    traceDigit (Syn.shift p) (Syn.shift k) (Syn.shift m) (Syn.shift B) (var 0))) :
    Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B := by
  refine packed_same ?_
  ipra_enter [hi] using [subst_pairT]
  exact ipra_chain [digitProgram_at _ _ _ _ _, h.allOpen.wk.impE hi, ← digitProgram_at _ _ _ _ _]

theorem traceSignature_prefix {r : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le r N)
    (e : Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B) :
    Γ ⊢[PRAAx] traceSignature p k m r A ≐ traceSignature p k m r B := by
  refine traceSignature_ext ?_
  ipra_enter [hi] with [hp,hr,e] using [subst_prime,subst_traceSignature]
  exact traceDigit_eq hp (lt_of_lt_of_le hi hr) e

theorem traceSignature_eq_of_modAt (N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (h : Γ ⊢[PRAAx] modAt p k A B m m) :
    Γ ⊢[PRAAx] traceSignature p k m N A ≐ traceSignature p k m N B := by
  refine traceSignature_ext ?_
  ipra_enter [_i] with [hp,ha,hb,h] using [subst_prime,subst_integralRect,subst_modAt]
  exact powerTraceResidue_eq_of_modAt (succ (var 0)) hp ha hb h

#print axioms traceSignature_lt
#print axioms traceSignature_at
#print axioms traceDigit_eq
#print axioms traceSignature_ext
#print axioms traceSignature_prefix
#print axioms traceSignature_eq_of_modAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation

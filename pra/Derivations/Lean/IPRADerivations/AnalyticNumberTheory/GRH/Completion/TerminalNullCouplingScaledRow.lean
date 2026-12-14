import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScaledCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumScale

/-! Sum all coordinate choices for a fixed term. Only the packed label must agree throughout this row. -/

set_option autoImplicit false
set_option maxHeartbeats 1670000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (address subst_address volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)
open ReplayLinear (transposeInput tariffsAt)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDeterminantPrimeIntegral (integral_multiply)
open TerminalFillingKronecker (totalDegree substitutedExponent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowIndex (p Q b F W A J L R N d t w : PTm n) :=
  wordIndex p J (enumerated p Q b F W A J L t w) L + substitutedExponent R (succ d) N
ipra_subst rowIndex [subst_wordIndex,subst_enumerated,substitutedExponent,subst_pairT]

def commonIndex (p Q b F W A J L R N d t i : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift F) (repeatedCount (Syn.shift p) (Syn.shift J) (Syn.shift L))) ⟶
    rowIndex (Syn.shift p) (Syn.shift Q) (Syn.shift b) (Syn.shift F) (Syn.shift W)
      (Syn.shift A) (Syn.shift J) (Syn.shift L) (Syn.shift R) (Syn.shift N) (Syn.shift d)
      (Syn.shift t) (var 0) ≐ Syn.shift i)
ipra_subst commonIndex [Syn.subst_shift,Syn.shift_subst,subst_rowIndex,subst_repeatedCount]

def rowsData (p X V Y f : PTm n) := pairT (pairT p X) (pairT (pairT V Y) f)
ipra_subst rowsData

def rowValue : PTm 2 :=
  let u := fstT (var 1)
  let v := sndT (var 1)
  rawSum (fstT u) (sndT u) (fstT (fstT v)) (sndT (fstT v)) (var 0) (sndT v)

theorem row_value_at (p X V Y f t : PTm n) :
    Γ ⊢[PRAAx] inst2 rowValue t (rowsData p X V Y f) ≐ rawSum p X V Y t f := by
  ipra_eval [rowValue,rowsData,subst_rawSum]

theorem scaled_row (p Q b F W A J L R c Y D d N j E X t i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ht : Γ ⊢[PRAAx] lt t (pw (Q*b*W) (repeatedCount p J L)))
    (h : Γ ⊢[PRAAx] commonIndex p Q b F W A J L R N d t i) :
    let f := pw F (repeatedCount p J L)
    let V := catalogue p Q b F W A J L R c Y
    Γ ⊢[PRAAx] inst2 (rationalRowBody wordBody) t (pairT f (wordData p D d N j E X V)) ≐
      onTarget d (combinedDegree p E A J L R N) j i
        (multiply (unitScale p D d L c) (natCode (inst2 rowValue t (rowsData p X V Y f)))) := by
  dsimp only
  refine (rational_row_at _ _ _ _).eqTrans ?_
  ipra_rw [row_value_at] using [subst_onTarget,subst_multiply,subst_natCode]
  refine sum_scaled_target (offB wordBody) rawCell _ _ _ _ _ _ _ _ ?_
  ipra_enter [hw] with [hp,ht] using [subst_prime,subst_repeatedCount,subst_catalogue,subst_rawData,
    subst_wordData,subst_unitScale,subst_combinedDegree,subst_pairT,pw]
  ipra_scope w sh Δ shifting [p,Q,b,F,W,A,J,L,R,c,Y,D,d,N,j,E,X,t]
  have e := h.allOpen.wk.impE hw
  refine (scaled_cell p' Q' b' F' W' A' J' L' R' c' Y' D' d' N' j' E' X' t' w hp ht hw).eqTrans ?_
  ipra_rw [← e] using [subst_onTarget]

#print axioms row_value_at
#print axioms scaled_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

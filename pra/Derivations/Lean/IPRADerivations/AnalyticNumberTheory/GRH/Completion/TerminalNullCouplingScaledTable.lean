import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingScaledRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingMaskCoefficient

/-! A single masked natural sum suffices for the full rational catalogue once its term indices agree with the polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def matchesIndices (p Q b F W A J L R N d P : PTm n) :=
  Fm.all (lt (var 0) (count (Syn.shift P)) ⟶
    commonIndex (Syn.shift p) (Syn.shift Q) (Syn.shift b) (Syn.shift F) (Syn.shift W)
      (Syn.shift A) (Syn.shift J) (Syn.shift L) (Syn.shift R) (Syn.shift N) (Syn.shift d)
      (var 0) (exponent (Syn.shift P) (var 0)))
ipra_subst matchesIndices [Syn.subst_shift,Syn.shift_subst,subst_commonIndex,subst_exponent,subst_count]

theorem scaled_table (p Q b F W A J L R c Y D d N j E X P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (cnt : Γ ⊢[PRAAx] count P ≐ pw (Q*b*W) (repeatedCount p J L))
    (idx : Γ ⊢[PRAAx] matchesIndices p Q b F W A J L R N d P) :
    let V := catalogue p Q b F W A J L R c Y
    let f := pw F (repeatedCount p J L)
    let K := catalogueSize p Q b F W J L
    Γ ⊢[PRAAx] RationalFiniteSum.sum wordBody K (wordData p D d N j E X V) ≐
      onTarget d (combinedDegree p E A J L R N) j j (multiply (unitScale p D d L c)
        (natCode (maskedTotal rowValue P (rowsData p X V Y f) j))) := by
  dsimp only
  refine (RationalSumSegments.sum_congr wordBody (congrMul cnt.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  refine (rational_sum_rows wordBody (count P) _ _).eqTrans ?_
  refine sum_masked_target (rationalRowBody wordBody) labelCell rowValue _ _ _ _ _ _ _ _ ?_
  ipra_enter [ht] with [hp,cnt] using [subst_prime,subst_count,subst_repeatedCount,
    subst_wordData,subst_unitScale,subst_combinedDegree,subst_catalogue,subst_pairT,subst_rowsData,pw]
  ipra_scope t sh Δ shifting [p,Q,b,F,W,A,J,L,R,c,Y,D,d,N,j,E,X,P]
  have h := idx.allOpen.wk.impE ht
  ipra_rw [label_cell_at] using [subst_onTarget]
  exact scaled_row p' Q' b' F' W' A' J' L' R' c' Y' D' d' N' j' E' X' t (exponent P' t)
    hp (lt_congr (.eqRefl _) cnt ht) h

#print axioms scaled_table

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

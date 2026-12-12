import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftIndexWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateExactFees

/-! The original binary index budget also pays for the signed
harmonic-log columns at arbitrary schedules. One additional numerator
unit absorbs the final ceiling of the finite fee. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftIndexBudget

open_ipra
open LeanProofs.IPRA.Analysis
open EffectiveIndexBound (succ_le_two_pow_strictBinaryLength)
open GammaEulerMesh (factorial_positive)
open Harmonic (S)
open HarmonicChebyshev (S_mono)
open HarmonicUpper (harmonic_upper)
open PolynomialBisection (zle_scale_cancel)
open Products (fact)
open QuarticTaylorBudgets (strictBinaryLength)
open TerminalEmbeddingSource (fees)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column column_reads)
open TerminalLiftIndexScan (total)
open TerminalLiftIndexWeight (localCap charge)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateExactFees (fee bounds)

variable {Γ : List (Fm PTm 1)}

def caps (e : ZB) (N X U E j x : PTm 1) :=
  let sh (t : PTm 1) := Syn.shift t
  Fm.all (lt (var 0) (sh j) ⟶ localCap e (sh N) (sh X) (sh U) (sh E) (var 0) (sh x))

def bits (N X U E : PTm 1) :=
  let K := strictBinaryLength N
  let T := strictBinaryLength X
  K*E+T*(succ T*U)

theorem estimate (e : ZB) (M L N X U E j : PTm 1)
    (h : Γ ⊢[PRAAx] caps e N X U E j (var 0)) :
    Γ ⊢[PRAAx] zle ((weighted e (column M L)).sum j (var 0))
      (ZT.ofNat (fact L*bits N X U E)) := by
  let w := weighted e (column M L)
  let K := strictBinaryLength N
  let T := strictBinaryLength X
  have hN : Γ ⊢[PRAAx] le N (pw two K) :=
    le_trans (le_succ_self N) (succ_le_two_pow_strictBinaryLength N)
  have hX : Γ ⊢[PRAAx] le X (pw two T) :=
    le_trans (le_succ_self X) (succ_le_two_pow_strictBinaryLength X)
  have read := column_reads (Γ := Γ) M L j (var 0)
  rw [at_variable M,at_variable L] at read
  have gain : Γ ⊢[PRAAx] TerminalLiftIndexScan.rows w N X U (K*fact L*E) (T*fact L) j (var 0) := by
    unfold TerminalLiftIndexScan.rows
    ipra_enter [hi] with [hN,hX] using [fact]
    exact charge e _ _ _ _ _ _ _ _ _ _ _ hN hX (read.allOpen.wk.impE hi) (h.allOpen.wk.impE hi)
  have paid := total w _ _ _ _ _ _ _ gain
  have size := le_trans (S_mono U hX) (harmonic_upper T U)
  change Γ ⊢[PRAAx] zle (w.sum j (var 0)) (ZT.ofNat (fact L*(K*E+T*(succ T*U))))
  ipra_zle zsl paid + 𝔞 (T*fact L)*sl size

theorem index (z : Chart) (s : SourceData) (D M L N X U E I : PTm 1)
    (hd : Γ ⊢[PRAAx] le one z.clearing)
    (h : Γ ⊢[PRAAx] caps (fees z.index one z.degree) N X U E (z.extent s) (var 0))
    (funded : Γ ⊢[PRAAx] le (D*bits N X U E+z.clearing) (z.clearing*I)) :
    Γ ⊢[PRAAx] zle (fee z s D M L z.index) (ZT.ofNat I) := by
  have hz := Common.one_le_mul _ _ hd (factorial_positive L)
  have bound := estimate _ M L N X U E _ h
  have ceil := (bounds (ZT.ofNat D*(weighted (fees z.index one z.degree) (column M L)).sum
    (z.extent s) (var 0)) _ hz).andE₂
  apply zle_scale_cancel hz
  unfold fee
  ipra_zle zsl ceil + 𝔞 D*zsl bound + 𝔞 (fact L)*sl funded

#print axioms estimate
#print axioms index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftIndexBudget

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalShift
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PairedMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexAdjustedPrices

/-! # Effect of the common filling adjustment on the auxiliary multiplier

The integral adjustment has least possible absolute value among
scalars paying both deficits. Its square cancels the entire change
of the absolute gamma multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open PhiLower (prime_two)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Primes (prime)
open RationalAddressScale (content content_nonzero)
open RationalArithmetic (multiply)
open RationalLocalInversion (scaleMat)
open RationalMatrixValuation (pairedProduct_cancel)
open RationalPrimeValuation (nonzero value value_multiply pairedScale_nonzero absCross pairedScale_minimal)
open TerminalLatticeSample (auxiliaryMap)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

namespace TerminalIndexStack.BasisExponents

variable (a : Data 1) (L r : PTm 1) (z j : ZT 2) (d : PTm 2) (N : PTm 1)

theorem adjustment_minimal {c : PTm 1} (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶
      zle (ZT.ofNat zero) (value (var 0) (Syn.shift c)) ⋏ (lt (var 0) (Syn.shift N) ⟶
        zle (leftCost a L r (var 0) (var 1) j - z) (value (var 0) (Syn.shift c)) ⋏
        zle (rightCost a L r (var 0) (var 1) j d - z) (value (var 0) (Syn.shift c))))) :
    let b := adjustment a L r z j d N
    Γ ⊢[PRAAx] le (absCross b c) (absCross c b) := by
  intro b
  apply pairedScale_minimal _ _ _ _ hc
  have id₂ : (![var 0,var 1] : Fin 2 → PTm 2) = Syn.var := by
    funext i
    fin_cases i <;> rfl
  have same (v : ZT 2) : v.subst ![var 0,var 1] = v := by
    rw [id₂]
    simp only [ZT.subst,Syn.subst_id]
  rw [show Syn.shift (var 0 : PTm 1) = (var 1 : PTm 2) from rfl,same,same]
  exact h

theorem gamma_rescaled {c i k : PTm 1} (hc : Γ ⊢[PRAAx] nonzero c)
    (hi : Γ ⊢[PRAAx] lt i a.rows) (hk : Γ ⊢[PRAAx] lt k a.coordinates)
    (hn : Γ ⊢[PRAAx] nonzero (cell a.filling i k)) :
    let b := { a with filling := scaleMat c a.filling a.rows a.coordinates }
    let X := multiply (multiply c c) (gammaScale b L r)
    let Y := gammaScale a L r
    Γ ⊢[PRAAx] absCross X Y ≐ absCross Y X := by
  intro b X Y
  let y (P : PTm 1) := pairT P (pairT r (monus a.columns r))
  let t := a.classes * monus a.columns r
  let u (P : PTm 1) := multiply (content (auxiliaryMap false) L a.degree (y P) t a.group a.coordinates)
    (content (auxiliaryMap true) L a.degree (y P) t a.group one)
  have h (P : PTm 1) : Γ ⊢[PRAAx] nonzero (u P) :=
    (value_multiply two _ _ prime_two (content_nonzero _ _ _ _ _ _ _)
      (content_nonzero _ _ _ _ _ _ _)).andE₁
  exact pairedProduct_cancel hc hi hk hn (h a.conjugate) (h a.original)

#print axioms adjustment_minimal
#print axioms gamma_rescaled

end TerminalIndexStack.BasisExponents

namespace SpreadRamifiedIndex.RegularWitness

open TerminalIndexStack.BasisExponents (adjustment adjusted gamma_rescaled)

variable (w : RegularWitness) (S : Inputs) (t D : PTm 1)

def multiplier :=
  let o := w.orbit
  let J := w.projection.span.reader
  adjustment o.profile o.frame.cut (o.selectedRank S t D)
    (o.basisAllowance S t D) (o.readerPrice J) (o.blockPrice S t D) (o.horizon S t D J)

theorem multiplier_nonzero : Γ ⊢[PRAAx] nonzero (w.multiplier S t D) :=
  pairedScale_nonzero _ _ _ _

theorem gamma_adjusted {i k : PTm 1} (live : Γ ⊢[PRAAx] w.liveFilling i k) :
    let c := w.multiplier S t D
    let X := multiply (multiply c c) ((w.adjustedFrame S t D).gammaAmount S t D)
    let Y := w.gammaAmount S t D
    Γ ⊢[PRAAx] absCross X Y ≐ absCross Y X := by
  intro c X Y
  have h := gamma_rescaled w.orbit.profile w.orbit.frame.cut (w.orbit.selectedRank S t D)
    (w.multiplier_nonzero S t D) live.andE₁ live.andE₂.andE₁ live.andE₂.andE₂
  simp only [X,Y,c,gammaAmount,adjustedFrame,adjustedData,adjusted,multiplier,
    orbit,OrbitWitness.profile,OrbitWitness.selectedRank,OrbitWitness.scheduledSteps] at h ⊢
  exact h

#print axioms gamma_adjusted

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

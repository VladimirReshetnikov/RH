import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimePooledFees
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDyadicFactors
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSquareRatios

/-! # Rounding once before repeating a signed prime row

A bound at precision 2^p pays for one copy of the pooled error.
Repeating the row a positive number of times covers that copy. The
two additional dyadic charges can be kept without any loss. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_variable)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {Γ : List (Fm PTm 1)}

def pooledTable (R : ZB) (G h Z A C : PTm 1) :=
  uniform (combine R (pooledRow G h Z A C) one) one

theorem pooled_repeat (R : ZB) (G h Z A C p m : PTm 1) (a : ZT 1)
    (hm : Γ ⊢[PRAAx] le one m)
    (low : Γ ⊢[PRAAx] zle
      (ZT.ofNat (pw two p)*(a-ZT.ofNat m*R.val p (var 0)-ZT.ofNat (h*Z*A*val p G)))
      (ZT.ofNat (h*C))) :
    Γ ⊢[PRAAx] zle a ((fees (pooledTable R G h Z A C) one m).val p (var 0)) := by
  let E := pooledRow G h Z A C
  have paid : Γ ⊢[PRAAx] zle (a-ZT.ofNat m*R.val p (var 0)) (E.val p (var 0)) := by
    apply pooled_floor
    rw [at_variable,at_variable,at_variable]
    exact low
  have read := pooled_at (Δ := Γ) G h Z A C p (var 0)
  have add := combine_at (Δ := Γ) R E one p (var 0)
  have all := Foundations.SignedUniformColumns.total (Γ := Γ) (combine R E one) m one p (var 0)
  simp only [at_variable] at read add all
  ipra_zle [pooledTable,E] zsl paid +
    𝔞 (h*Z*A*val p G+quo (h*C) (pw two p))*sl hm with
    ZT.toZ_eq all + 𝔞 m*ZT.toZ_eq add + (𝔞 m-1)*ZT.toZ_eq read

theorem dyadic_sum_nonnegative (D J c m p : PTm 1) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (((dyadicFamily D J c).feeSum m).val p (var 0)) := by
  have eq := Foundations.SignedUniformColumns.total (Γ := Γ) (dyadicRow c) m one p (var 0)
  rw [dyadic_at,at_variable,at_variable] at eq
  ipra_zle [Family.feeSum,dyadicFamily,constantFamily] 𝔞 (m*quo c (pw two p)) with ZT.toZ_eq eq

theorem pooled_threshold (R : ZB) (G h Z A C D J j p m u v : PTm 1) (X Y : ZT 1)
    (hm : Γ ⊢[PRAAx] le one m)
    (low : Γ ⊢[PRAAx] zle
      (ZT.ofNat (pw two p)*(X-Y-ZT.ofNat m*R.val p (var 0)-ZT.ofNat (h*Z*A*val p G)))
      (ZT.ofNat (h*C))) :
    let B := dyadicFamily D J h
    let V := combine (fees (pooledTable R G h Z A C) one m) (B.feeSum j) v
    Γ ⊢[PRAAx] zle (X-ZT.ofNat u*(squareRow B j).val p (var 0)-V.val p (var 0)) Y := by
  intro B V
  have base := pooled_repeat R G h Z A C p m (X-Y) hm low
  have pos := dyadic_sum_nonnegative (Γ := Γ) D J h j p
  have sq := combine_at (Δ := Γ) (B.feeSum j) (B.feeSum j) one p (var 0)
  have vol := combine_at (Δ := Γ) (fees (pooledTable R G h Z A C) one m) (B.feeSum j) v p (var 0)
  simp only [at_variable] at sq vol
  ipra_zle [B,V,squareRow] zsl base + 𝔞 (two*u+v)*zsl pos with
    𝔞 u*ZT.toZ_eq sq + ZT.toZ_eq vol

#print axioms pooled_repeat
#print axioms dyadic_sum_nonnegative
#print axioms pooled_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

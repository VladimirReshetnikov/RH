import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn
import IPRADerivations.Foundations.SignedScaledCeiling

/-! # Signed heights with one rounding for the finite sum

The infinite contribution a is in units of 1/K. A finite row R is
summed against the prime logarithms in units of 1/(c F). The target H
is in units of 1/(U F). The common scale allows cancellation between
different contributions before either sign has been discarded. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (scaled_ceiling zceil)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalCorrectedGain (net net_at aggregate)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

structure Scale where
  K : PTm 1
  U : PTm 1
  F : PTm 1
  c : PTm 1
  N : PTm 1
  w : PTm 2

def total (s : Scale) (R : ZB) := (weighted R s.w).sum s.N (var 0 : PTm 1)

def bound (s : Scale) (a : ZT 1) (R : ZB) (H : ZT 1) :=
  zle (ZT.ofNat (s.U*s.F*s.c)*a + ZT.ofNat (s.K*s.U)*total s R) (ZT.ofNat (s.K*s.c)*H)

def combine (A B : ZB) (u : PTm 1) := net B (-A) u

theorem combine_at {n : ℕ} {Δ : List (Fm PTm n)} (A B : ZB) (u : PTm 1) (p x : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((combine A B u).val p x) (A.val p x+ZT.ofNat (scalarAt u x)*B.val p x) := by
  apply ZT.derive
  unfold combine
  rw [ZT.toZ_eq (net_at B (-A) u p x),ZT.toZ_sub,ZT.toZ_add]
  change _ - ZT.toZ Δ (-(A.val p x)) = _
  rw [ZT.toZ_neg]
  ring

theorem total_combine (s : Scale) (A B : ZB) (u : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq (total s (combine A B u)) (total s A+ZT.ofNat u*total s B) := by
  apply ZT.derive
  unfold total combine
  rw [ZT.toZ_eq (aggregate B (-A) u s.w s.N (var 0)),at_variable,ZT.toZ_sub,ZT.toZ_add]
  rw [show ZT.toZ Γ ((weighted (-A) s.w).sum s.N (var 0)) = _ from
    ZB.toZ_sum_neg (weighted A s.w) s.N (var 0)]
  ring

variable {s : Scale} {A B : ZB} {a b H J : ZT 1}

theorem product (u : PTm 1) (ha : Γ ⊢[PRAAx] bound s a A H) (hb : Γ ⊢[PRAAx] bound s b B J) :
    Γ ⊢[PRAAx] bound s (a+ZT.ofNat u*b) (combine A B u) (H+ZT.ofNat u*J) := by
  unfold bound at *
  ipra_zle zsl ha + 𝔞 u*zsl hb with -𝔞 (s.K*s.U)*ZT.toZ_eq (total_combine s A B u)

theorem mono (h : Γ ⊢[PRAAx] bound s b B J)
    (arch : Γ ⊢[PRAAx] zle a b) (finite : Γ ⊢[PRAAx] zle (total s A) (total s B))
    (budget : Γ ⊢[PRAAx] zle J H) : Γ ⊢[PRAAx] bound s a A H := by
  unfold bound at *
  ipra_zle zsl h + 𝔞 (s.U*s.F*s.c)*zsl arch + 𝔞 (s.K*s.U)*zsl finite + 𝔞 (s.K*s.c)*zsl budget

theorem of_primes {M L : PTm 1} (hw : s.w = column M L)
    (h : Γ ⊢[PRAAx] bound s b B J) (arch : Γ ⊢[PRAAx] zle a b)
    (finite : Γ ⊢[PRAAx] primeMajorant A B s.N) (budget : Γ ⊢[PRAAx] zle J H) :
    Γ ⊢[PRAAx] bound s a A H := by
  apply mono h arch _ budget
  unfold total
  rw [hw]
  exact weighted_column_le A B M L s.N finite

theorem rounded (hc : Γ ⊢[PRAAx] le one s.c) (hf : Γ ⊢[PRAAx] le one s.F)
    (h : Γ ⊢[PRAAx] bound s a A H) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (s.U*s.F)*(a+zceil (ZT.ofNat s.K*total s A) (s.c*s.F)-ZT.ofNat one))
      (ZT.ofNat s.K*H) :=
  scaled_ceiling s.K s.U s.F s.c a (total s A) H hc hf h

#print axioms combine_at
#print axioms total_combine
#print axioms product
#print axioms of_primes
#print axioms rounded

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

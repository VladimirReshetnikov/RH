import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMass
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTransfer

/-! # Pricing a finite row cleared by a common scalar

Suppose multiplying by q clears all finite denominators. Apply the
product formula with the negative of the original row. The only mesh
condition is on that row. It costs one real unit and the logarithm
of q can be measured at an independent precision D. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_scale_cancel)
open Primes (prime)
open Products (fact)
open RationalPrimeValuation (value nonnegativeTail nonnegativeTail_of_cover)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainWeight (column column_reads upperBounds size size_neg signed_height)
open GRH.TerminalGainPrice (at_variable)

variable {Γ : List (Fm PTm 1)} {s : Scale} {R : ZB} {q M L D : PTm 1} {a ζ H : ZT 1}

def clears (s : Scale) (R : ZB) (q : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
    zle (R.val (var 0) (var 1))
      (ZT.ofNat (Syn.shift s.c)*value (var 0) (Syn.shift q)))

theorem upper_of_clears (tail : Γ ⊢[PRAAx] nonnegativeTail q s.N)
    (int : Γ ⊢[PRAAx] clears s R q) :
    Γ ⊢[PRAAx] upperBounds (-R) s.N (var 0) q s.c one := by
  unfold GRH.TerminalGainWeight.upperBounds
  ipra_enter [hp]
  ipra_split
  · ipra_enter [hi] with [hp]
    have h := (int.allOpen.wk.wk.impE hi).impE hp
    change _ ⊢[PRAAx] zle _ (ZT.ofNat one*(-R.val (var 0) (var 1)))
    ipra_zle [one,Syn.shift] zsl h with natEq (Prf.eqRefl one)
  exact tail.allOpen.wk.impE hp

theorem integral_transfer_tail (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D ζ)
    (tail : Γ ⊢[PRAAx] nonnegativeTail q s.N)
    (int : Γ ⊢[PRAAx] clears s R q)
    (mesh : Γ ⊢[PRAAx] le (size R s.N (var 0)) (s.c*M))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat (s.U*s.F)*(ZT.ofNat D*a+ZT.ofNat s.K*ζ)+
      ZT.ofNat (s.K*D*s.U*s.F)) (ZT.ofNat (s.K*D)*H)) :
    Γ ⊢[PRAAx] bound s a R H := by
  have finite := upper_of_clears (s := s) tail int
  have logs := column_reads (Γ := Γ) M L s.N (var 0 : PTm 1)
  rw [at_variable,at_variable,← hw] at logs
  have h := signed_height (-R) s.w hd hm hl logs arch finite
  rw [← hf] at h
  have mass := le_congr (size_neg R s.N (var 0)).eqSymm (.eqRefl _) mesh
  have minus : ZT.toZ Γ ((weighted (-R) s.w).sum s.N (var 0)) =
      -ZT.toZ Γ ((weighted R s.w).sum s.N (var 0)) :=
    ZB.toZ_sum_neg (weighted R s.w) s.N (var 0)
  unfold bound total
  apply zle_scale_cancel (Common.one_le_mul _ _ hd hm)
  ipra_zle [one] 𝔞 (s.K*s.U)*zsl h + 𝔞 (s.K*s.U*D*s.F)*sl mass +
    𝔞 (s.c*M)*zsl pay with -𝔞 (s.K*s.U*D*M)*minus

theorem integral_transfer (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D ζ)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf q) s.N)
    (int : Γ ⊢[PRAAx] clears s R q)
    (mesh : Γ ⊢[PRAAx] le (size R s.N (var 0)) (s.c*M))
    (pay : Γ ⊢[PRAAx] zle (ZT.ofNat (s.U*s.F)*(ZT.ofNat D*a+ZT.ofNat s.K*ζ)+
      ZT.ofNat (s.K*D*s.U*s.F)) (ZT.ofNat (s.K*D)*H)) :
    Γ ⊢[PRAAx] bound s a R H :=
  integral_transfer_tail hw hf hd hm hl arch (nonnegativeTail_of_cover cover) int mesh pay

#print axioms upper_of_clears
#print axioms integral_transfer_tail
#print axioms integral_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.DenominatorExponent
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTableRate

/-! # Transfer a signed height along a common rational multiplier

The local comparison adds a signed row R, with multiplicity m, to the
original fees A. The real comparison adds an upper bound for the
logarithm of the multiplier. Applying the product formula cancels those
additions, up to the explicit mesh error for R alone.
-/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_scale_cancel zle_refl)
open Primes (prime)
open Products (fact)
open RationalPrimeValuation (value value_nonnegative_of_lt)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf subst_denominatorOf)
open GRH.TerminalGainWeight (column column_reads upperBounds size signed_height)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalDeterminantProduct (primeMajorant)

/-- It suffices to compare the varying local data at primes below N
when N covers the denominator of the unpowered rational. -/
theorem upper_of_cover {n : ℕ} {Δ : List (Fm PTm n)} {N x q S m : PTm n} {R : ZB}
    (cover : Δ ⊢[PRAAx] lt (denominatorOf q) N)
    (h : Δ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      zle (-(ZT.ofNat (Syn.shift S)*value (var 0) (Syn.shift q)))
        (ZT.ofNat (Syn.shift m)*R.val (var 0) (Syn.shift x)))) :
    Δ ⊢[PRAAx] upperBounds R N x q S m := by
  unfold GRH.TerminalGainWeight.upperBounds
  ipra_enter [hp] with [cover] using [subst_denominatorOf]
  ipra_split
  · exact .impI ((h.allOpen.wk.wk.impE Prf.hyp0).impE hp.wk)
  · exact .impI (value_nonnegative_of_lt hp.wk (le_trans cover.wk Prf.hyp0))

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B R : ZB} {q M L m E : PTm 1} {a ζ H : ZT 1}

def allowance (s : Scale) (R : ZB) (m M E : PTm 1) :=
  le (s.U*m*s.F*size R s.N (var 0)) (s.c*M*E)

theorem transfer_combined (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (places : Γ ⊢[PRAAx] upperBounds R s.N (var 0) q s.c m)
    (pay : Γ ⊢[PRAAx] allowance s R m M E)
    (price : Γ ⊢[PRAAx] bound s (a+ζ) (combine A R m) H) :
    Γ ⊢[PRAAx] bound s a A (H+ZT.ofNat E) := by
  have logs := column_reads (Γ := Γ) M L s.N (var 0 : PTm 1)
  rw [at_variable,at_variable,← hw] at logs
  have h := signed_height R s.w hd hm hl logs arch places
  rw [← hf] at h
  have eq := total_combine (Γ := Γ) s A R m
  unfold allowance at pay
  unfold bound at price ⊢
  unfold total at price eq ⊢
  apply zle_scale_cancel hm
  ipra_zle 𝔞 M*zsl price + 𝔞 s.U*zsl h + 𝔞 s.K*sl pay with 𝔞 (M*s.K*s.U)*ZT.toZ_eq eq

theorem transfer (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (places : Γ ⊢[PRAAx] upperBounds R s.N (var 0) q s.c m)
    (pay : Γ ⊢[PRAAx] allowance s R m M E)
    (localBound : Γ ⊢[PRAAx] primeMajorant (combine A R m) B s.N)
    (price : Γ ⊢[PRAAx] bound s (a+ζ) B H) :
    Γ ⊢[PRAAx] bound s a A (H+ZT.ofNat E) :=
  transfer_combined hw hf hd hm hl arch places pay
    (of_primes hw price (zle_refl _) localBound (zle_refl _))

#print axioms upper_of_cover
#print axioms transfer_combined
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

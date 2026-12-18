import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeNormTransfer
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFinitePrescribed
import IPRADerivations.Foundations.SignedFloor

/-! # The least correction for a fixed pair of valuation columns

At every retained prime choose the least integer clearing the signed
difference at scale c. The resulting primitive rational satisfies the
local comparison unconditionally for positive c. Any logarithmic
upper bound for the finite part of any other admissible correction
also applies to this one. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_bounds zceil_le)
open GRH.TerminalDeterminantProduct (localBounds)
open Primes (prime)
open RationalFinitePart (prescribed subst_prescribed value_prescribed leBelow part part_le live
  logPrice under_part weighted_change adjustment)
open RationalLogarithmRate (under under_mono under_compare Enclosure)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (value integralTail nonzero)
open RationalSupMetric (numeratorOf denominatorOf)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)}
  {A B : ZB} {N q c K : PTm 1} {ζ : ZT 1}

def leastCorrection (A B : ZB) (c N : PTm 1) :=
  let d := zceil (A.val (var 0) (var 1)-B.val (var 0) (var 1)) (Syn.shift c)
  prescribed d N (var 0)

theorem read_least (A B : ZB) (c : PTm 1) (hp : Δ ⊢[PRAAx] prime (var 0))
    (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N)) :
    Δ ⊢[PRAAx] ZT.eq (value (var 0) (Syn.shift (leastCorrection A B c N)))
      (zceil (A.val (var 0) (var 1)-B.val (var 0) (var 1)) (Syn.shift c)) := by
  let d := zceil (A.val (var 0) (var 1)-B.val (var 0) (var 1)) (Syn.shift c)
  have read : Syn.shift (leastCorrection A B c N) = prescribed d (Syn.shift N) (var 1) := by
    rw [leastCorrection,Syn.shift,subst_prescribed,Syn.subst_var]
    rfl
  rw [read]
  have eq : d.subst ![var 0,var 1] = d :=
    congrArg₂ ZT.mk (inst2_vars d.pos) (inst2_vars d.neg)
  have h := value_prescribed d (var 1) hp hi
  rw [eq] at h
  exact h

theorem least_local (A B : ZB) (N : PTm 1) (hc : Γ ⊢[PRAAx] le one c) :
    Γ ⊢[PRAAx] localBounds A B (leastCorrection A B c N) c N (var 0) := by
  unfold localBounds
  ipra_enter [hi,hp] with [hc]
  have a := (zceil_bounds (A.val (var 0) (var 1)-B.val (var 0) (var 1)) _ hc).andE₁
  have e := read_least (N := N) A B c hp hi
  ipra_zle [Syn.shift] zsl a with 𝔞 (Syn.shift c)*ZT.toZ_eq e

theorem least_below (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] localBounds A B q c N (var 0)) :
    Γ ⊢[PRAAx] leBelow N (leastCorrection A B c N) q := by
  unfold leBelow
  ipra_enter [hi,hp] with [hc]
  have p := (h.allOpen.wk.wk.impE hi).impE hp
  refine PolynomialBisection.zle_congr (ZT.toZ_eq (read_least (N := N) A B c hp hi)).symm rfl ?_
  ipra_scope ℓ sh Ξ
  change Ξ ⊢[PRAAx] zle (A.val (var 0) (var 1))
    (B.val (var 0) (var 1) + ZT.ofNat (Syn.shift c)*value (var 0) (Syn.shift q)) at p
  exact zceil_le _ (value (var 0) (Syn.shift q)) (Syn.shift c) hc (by ipra_zle zsl p)

theorem least_under (hc : Γ ⊢[PRAAx] le one c)
    (h : Γ ⊢[PRAAx] localBounds A B q c N (var 0))
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf (part N q))) (denominatorOf (part N q)) K ζ) :
    let r := part N (leastCorrection A B c N)
    Γ ⊢[PRAAx] under (zabs (numeratorOf r)) (denominatorOf r) K ζ :=
  under_mono (.andI (live _ _) (denominator_positive _)) arch (part_le (least_below hc h))

def leastPrice (A B : ZB) (c N K : PTm 1) :=
  logPrice (part N (leastCorrection A B c N)) K

theorem least_price (A B : ZB) (c N : PTm 1) (hk : Γ ⊢[PRAAx] le one K) :
    let r := part N (leastCorrection A B c N)
    Γ ⊢[PRAAx] under (zabs (numeratorOf r)) (denominatorOf r) K (leastPrice A B c N K) :=
  (Enclosure.of_ratio hk (live _ _) (denominator_positive _) (le_refl _)).andE₁

theorem least_price_le (hc : Γ ⊢[PRAAx] le one c) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] localBounds A B q c N (var 0))
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf (part N q))) (denominatorOf (part N q)) K ζ) :
    Γ ⊢[PRAAx] zle (leastPrice A B c N K) (ζ+ZT.ofNat two) := by
  let r := part N (leastCorrection A B c N)
  have cut := least_under hc h arch
  have e := Enclosure.of_ratio hk (live N (leastCorrection A B c N))
    (denominator_positive r) (le_refl _)
  have p : Γ ⊢[PRAAx] zle (-(ZT.ofNat two-leastPrice A B c N K)) ζ :=
    under_compare hk cut e.andE₂ (le_refl _)
  ipra_zle zsl p

theorem least_integral (hc : Γ ⊢[PRAAx] le one c) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] localBounds A B q c N (var 0)) (tail : Γ ⊢[PRAAx] integralTail q N)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) K ζ) :
    Γ ⊢[PRAAx] zle (leastPrice A B c N K) (ζ+ZT.ofNat two) :=
  least_price_le hc hk h (under_part tail arch)

theorem least_discard (hc : Γ ⊢[PRAAx] le one c) (hk : Γ ⊢[PRAAx] le one K)
    (h : Γ ⊢[PRAAx] localBounds A B q c N (var 0)) (hq : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] zle (leastPrice A B c N K) (logPrice q K+adjustment q N K+ZT.ofNat (num 4)) := by
  have e : Γ ⊢[PRAAx] zle (leastPrice A B c N K) (logPrice (part N q) K+ZT.ofNat two) :=
    least_price_le hc hk h
      (Enclosure.of_ratio hk (live N q) (denominator_positive _) (le_refl _)).andE₁
  have d := (weighted_change N one hk hq).andE₁
  ipra_zle zsl e + zsl d

#print axioms least_price
#print axioms least_price_le
#print axioms least_integral
#print axioms least_discard
#print axioms read_least
#print axioms least_local
#print axioms least_below
#print axioms least_under

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

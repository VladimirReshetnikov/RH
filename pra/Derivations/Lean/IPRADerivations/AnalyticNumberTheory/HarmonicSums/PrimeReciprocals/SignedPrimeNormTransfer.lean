import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTail
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFinitePartSupport

/-! # Finite height transfer through a rational norm

If a correction has degree g, the rational norm can be used in place
of its g-th root. Multiply the actual column by g and pay the norm
once. Restricting the norm to primes below the cutoff preserves the
local comparisons and gives a representative with trivial tail.

The logarithmic price is that of the restricted norm. A tail
integrality proof suffices to use the original price unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open PolynomialBisection (zle_scale_cancel zle_congr zle_refl)
open Products (fact)
open RationalFinitePart (part subst_part value_part integral_part under_part)
open RationalPrimeValuation (integralTail nonnegativeTail_of_integral)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalGainWeight (column size)
open GRH.TerminalGainCopies (copies repeated)
open GRH.TerminalGainPrice (at_variable)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B : ZB} {q g M L E : PTm 1} {a ζ H : ZT 1}

theorem bound_of_copies (hg : Γ ⊢[PRAAx] le one g)
    (h : Γ ⊢[PRAAx] bound s (ZT.ofNat g*a) (copies A g) (ZT.ofNat g*H)) :
    Γ ⊢[PRAAx] bound s a A H := by
  have e := repeated (Γ := Γ) A s.w g s.N (var 0)
  rw [at_variable] at e
  unfold bound total at h ⊢
  apply zle_scale_cancel hg
  ipra_zle zsl h with 𝔞 (s.K*s.U)*ZT.toZ_eq e

theorem local_part {n : ℕ} {Δ : List (Fm PTm n)} {N x q c : PTm n}
    (h : Δ ⊢[PRAAx] localBounds A B q c N x) :
    Δ ⊢[PRAAx] localBounds A B (part N q) c N x := by
  unfold localBounds
  ipra_enter [hi,hp] using [subst_part]
  have p := (h.allOpen.wk.wk.impE hi).impE hp
  refine zle_congr rfl ?_ p
  rw [ZT.toZ_add,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_eq (value_part _ hp hi)]
  rfl

theorem norm_transfer (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hg : Γ ⊢[PRAAx] le one g)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf (part s.N q))) (denominatorOf (part s.N q)) s.K ζ)
    (h : Γ ⊢[PRAAx] localBounds (copies A g) B q s.c s.N (var 0))
    (pay : Γ ⊢[PRAAx] allowance s (B + -copies A g) one M E)
    (price : Γ ⊢[PRAAx] bound s (ZT.ofNat g*a+ζ) B (ZT.ofNat g*H-ZT.ofNat E)) :
    Γ ⊢[PRAAx] bound s a A H := by
  have tail : Γ ⊢[PRAAx] integralTail (part s.N q) s.N := by
    unfold integralTail
    ipra_enter [hp,hi] using [subst_part]
    exact integral_part _ hp hi
  have paid := transfer_tail hw hf hd hm hl arch (nonnegativeTail_of_integral tail)
    (local_part h) pay price
  exact bound_of_copies hg (mono paid (le_refl _) (le_refl _) (by ipra_zle 0))

theorem norm_of_integral (hw : s.w = column M L) (hf : s.F = fact L)
    (hd : Γ ⊢[PRAAx] le one s.K) (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hg : Γ ⊢[PRAAx] le one g)
    (arch : Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) s.K ζ)
    (tail : Γ ⊢[PRAAx] integralTail q s.N)
    (h : Γ ⊢[PRAAx] localBounds (copies A g) B q s.c s.N (var 0))
    (pay : Γ ⊢[PRAAx] allowance s (B + -copies A g) one M E)
    (price : Γ ⊢[PRAAx] bound s (ZT.ofNat g*a+ζ) B (ZT.ofNat g*H-ZT.ofNat E)) :
    Γ ⊢[PRAAx] bound s a A H :=
  norm_transfer hw hf hd hm hl hg (under_part tail arch) h pay price

theorem norm_allowance (hc : Γ ⊢[PRAAx] le one s.c)
    (mesh : Γ ⊢[PRAAx] le (size A s.N (var 0)) M) :
    Γ ⊢[PRAAx] allowance s A one M (s.U*s.F) := by
  unfold allowance
  ipra_le! with [mesh,hc]

#print axioms bound_of_copies
#print axioms local_part
#print axioms norm_transfer
#print axioms norm_of_integral
#print axioms norm_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

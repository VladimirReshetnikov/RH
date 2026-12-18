import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeIntegral
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeUnitCost

/-! # Pricing the prime row of a rational multiplier

The scalar can have a signed logarithmic price, allowing a strict
negative contribution from a denominator larger than the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value primeMajorant)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainCopies (copies constant_at)
open GRH.TerminalGainPrice (at_shift)
open GRH.TerminalGainWeight (column size)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open Products (fact)
open RationalLogarithmRate (under)
open RationalPrimeValuation (value subst_value)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Δ : List (Fm PTm n)}

def multiplierRow (q : PTm 1) : ZB :=
  let y := value (var 0) (scalarAt q (var 1))
  ⟨y.pos,y.neg⟩

theorem multiplier_at (q c : PTm 1) (p x : PTm n) :
    ZT.toZ Δ ((copies (multiplierRow q) c).val p x) =
      ZT.toZ Δ (ZT.ofNat (scalarAt c x)*value p (scalarAt q x)) := by
  have h : (multiplierRow q).val p x = value p (scalarAt q x) := by
    change (value (var 0) (scalarAt q (var 1))).subst ![p,x] = _
    simp only [subst_value,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [copies,weighted_value,constant_at,h]

variable {Γ : List (Fm PTm 1)} {s : Scale} {M L q X : PTm 1} {ζ : ZT 1}

def multiplierPrice (s : Scale) (q M X : PTm 1) (ζ : ZT 1) :=
  under (zabs (numeratorOf q)) (denominatorOf q) (s.U*s.F) ζ ⋏
  lt (denominatorOf q) s.N ⋏
  le (size (copies (multiplierRow q) s.c) s.N (var 0)) (s.c*M) ⋏
  zle (ζ+ZT.ofNat (s.U*s.F)) (ZT.ofNat X)

theorem multiplier_clears (s : Scale) (q : PTm 1) :
    Γ ⊢[PRAAx] clears s (copies (multiplierRow q) s.c) q := by
  unfold clears
  ipra_enter [_hi,_hp]
  refine zle_congr ?_ rfl (zle_refl _)
  rw [multiplier_at,at_shift,at_shift]
  rfl

theorem clears_le {R : ZB} (h : Γ ⊢[PRAAx] clears s R q) :
    Γ ⊢[PRAAx] primeMajorant R (copies (multiplierRow q) s.c) s.N := by
  unfold primeMajorant
  ipra_enter [hi,hp]
  refine zle_congr rfl ?_ ((h.allOpen.wk.wk.impE hi).impE hp)
  rw [multiplier_at,at_shift,at_shift]

theorem multiplier_price (hw : s.w = column M L) (hf : s.F = fact L)
    (ht : Γ ⊢[PRAAx] le one (s.U*s.F)) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (h : Γ ⊢[PRAAx] multiplierPrice s q M X ζ) :
    Γ ⊢[PRAAx] bound s (ZT.ofNat zero) (copies (multiplierRow q) s.c) (ZT.ofNat X) := by
  unfold multiplierPrice at h
  ipra_rcases h as ⟨arch,cover,mesh,pay⟩
  refine integral_transfer hw hf ht hm hl arch cover (multiplier_clears s q) mesh ?_
  ipra_zle 𝔞 (s.K*s.U*s.F)*zsl pay

#print axioms multiplier_price
#print axioms multiplier_clears
#print axioms clears_le

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

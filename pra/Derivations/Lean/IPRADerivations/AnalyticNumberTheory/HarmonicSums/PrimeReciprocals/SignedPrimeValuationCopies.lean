import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmTest
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeExactDivisor

/-! # Weighted cost of repeated valuations

The harmonic mesh only has to cover the prime cutoff. A positive
integer d ≤ 2^H then contributes at most H units per copy. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open GRH.TerminalGainCopies (copies copies_at repeated)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column)
open Products (fact)
open RationalLogarithmRate (under under_dyadic_scaled)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

variable {Γ : List (Fm PTm 1)} {M L : PTm 1}

theorem valuation_copies_at {n : ℕ} {Δ : List (Fm PTm n)} (d u : PTm 1) (p x : PTm n) :
    Δ ⊢[PRAAx] ZT.eq ((copies (valuationRow d) u).val p x)
      (ZT.ofNat (scalarAt u x*val p (scalarAt d x))) := by
  apply ZT.derive
  rw [copies_at,valuation_at]
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]

theorem valuation_dyadic (s : Scale) (d H : PTm 1) (hw : s.w = column M L)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hd : Γ ⊢[PRAAx] le one d) (cap : Γ ⊢[PRAAx] le d (pw two H)) :
    Γ ⊢[PRAAx] zle (total s (valuationRow d)) (ZT.ofNat (fact L*H)) := by
  have price : Γ ⊢[PRAAx] under d one (one*fact L) (ZT.ofNat (one*(fact L*H))) :=
    under_dyadic_scaled (Common.one_le_mul _ _ (le_refl one) (factorial_positive L))
      hd cap (by ipra_zle 0)
  have cost := valuation_price_exact (s := {s with K := one, U := one, c := one})
    (β := fact L*H) hw (le_refl one) hm hl price
  change Γ ⊢[PRAAx] zle (ZT.ofNat (one*s.F*one)*ZT.ofNat zero+
    ZT.ofNat (one*one)*total s (valuationRow d)) (ZT.ofNat (one*one)*ZT.ofNat (fact L*H)) at cost
  ipra_zle zsl cost

theorem valuation_copies_total (s : Scale) (d H u : PTm 1) (hw : s.w = column M L)
    (hm : Γ ⊢[PRAAx] le one M) (hl : Γ ⊢[PRAAx] le (M*s.N) L)
    (hd : Γ ⊢[PRAAx] le one d) (cap : Γ ⊢[PRAAx] le d (pw two H)) :
    Γ ⊢[PRAAx] zle (total s (copies (valuationRow d) u)) (ZT.ofNat (u*fact L*H)) := by
  have eq := repeated (Γ := Γ) (valuationRow d) s.w u s.N (var 0)
  rw [at_variable] at eq
  have price := valuation_dyadic s d H hw hm hl hd cap
  unfold total at price ⊢
  ipra_zle 𝔞 u*zsl price with -ZT.toZ_eq eq

#print axioms valuation_copies_at
#print axioms valuation_dyadic
#print axioms valuation_copies_total

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

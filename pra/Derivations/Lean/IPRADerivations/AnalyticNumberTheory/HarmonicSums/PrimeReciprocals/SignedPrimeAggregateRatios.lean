import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateCharges
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationColumn

/-! # The aggregate tests on the original scalar ratios

The two signed columns of length D, built from the ratios V and G, have
total charge −P vₗ(V) and −P vₗ(G). Consequently the two tests depend
on the ratios only through their valuations at the current prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_shift)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalPrimeValuation (value)
open RationalValuationColumn (chargesAt totalAt)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {M V G : PTm 2} {R : ZB}
  {q p D P m n j v u N K J : PTm 1}

def valuationBounds (V G : PTm 2) (R : ZB) (M : PTm 2) (u q p n j v m D P N : PTm 1) :=
  let c := D*P
  let b := slotAllowance q p c
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (-(ZT.ofNat (Syn.shift P) * value (var 0) V))
      (liftAllowance R M u m c N + ZT.ofNat (Syn.shift v * Syn.shift n * b)) ⋏
    zle (-(ZT.ofNat (Syn.shift P) * value (var 0) G))
      (ZT.ofNat (two * Syn.shift j * b)))

theorem valuation_charge (V : PTm 2) (P : PTm 1) (hd : Δ ⊢[PRAAx] le one (Syn.shift D)) :
    ZT.toZ Δ ((fees (chargesAt V P) one D).val (var 0) (var 1)) =
      ZT.toZ Δ (-(ZT.ofNat (Syn.shift P)*value (var 0) V)) := by
  have e := totalAt V P D (var 0) (var 1) (Γ := Δ) (by rw [at_shift]; exact hd)
  rw [at_shift,inst2_vars] at e
  exact ZT.toZ_eq e

theorem aggregate_of_valuation (K J : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] valuationBounds V G R M u q p n j v m D P N) :
    Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J (D*P)) (fees (chargesAt V P) one D)
      (fees (chargesAt G P) one D) R M u q p n j v m (D*P) N := by
  apply aggregate_of_point K J hq hp
  unfold pointBounds
  ipra_enter [hi,hl] with [hd]
  have obs := (h.allOpen.wk.wk.impE hi).impE hl
  exact .andI (zle_congr (valuation_charge V P hd).symm rfl obs.andE₁)
    (zle_congr (valuation_charge G P hd).symm rfl obs.andE₂)

theorem valuation_of_aggregate (hd : Γ ⊢[PRAAx] le one D)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J (D*P)) (fees (chargesAt V P) one D)
      (fees (chargesAt G P) one D) R M u q p n j v m (D*P) N) :
    Γ ⊢[PRAAx] valuationBounds V G R M u q p n j v m D P N := by
  have bounds := point_of_aggregate hq hp h
  unfold valuationBounds
  ipra_enter [hi,hl] with [hd]
  have obs := (bounds.allOpen.wk.wk.impE hi).impE hl
  exact .andI (zle_congr (valuation_charge V P hd) rfl obs.andE₁)
    (zle_congr (valuation_charge G P hd) rfl obs.andE₂)

#print axioms aggregate_of_valuation
#print axioms valuation_of_aggregate

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

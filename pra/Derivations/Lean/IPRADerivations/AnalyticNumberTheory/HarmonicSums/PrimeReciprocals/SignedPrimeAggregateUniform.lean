import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateScale

/-! # Exact equal division of the volume residual

The charge for a single lift subtracts its share of the full slot
allowance and its share of the valuation of the lift multiplier.
Multiplication by the number of lifts then recovers the initial volume
valuation exactly, even for signed corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_shift)
open PolynomialBisection (zle_congr zle_refl)
open Primes (prime)
open RationalPrimeValuation (value)
open RationalProductValues (pairedOrder)
open Valuation (val)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {N : PTm 1}

def residual (V M : PTm 2) (u q p n v m D N : PTm 1) : ZT 2 :=
  let ℓ := var 0
  let b := val ℓ (Syn.shift (pairedOrder q p (num 4)))
  let Q := pw two (Syn.shift N)
  let y := RationalProductValues.total (RationalFinitePart.family M) ℓ (Syn.shift m)
    (pairT (Syn.shift N) (Syn.shift u))
  (-(ZT.ofNat Q * value ℓ V)) - ZT.ofNat (Syn.shift D * Q) * y -
    ZT.ofNat (Syn.shift v * Syn.shift n * share ℓ (Syn.shift D) b (Syn.shift N))

private def body (z : ZT 2) : ZB := ⟨z.pos,z.neg⟩

private theorem body_at (z : ZT 2) : (body z).val (var 0) (var 1) = z := by
  change (⟨inst2 z.pos (var 0) (var 1),inst2 z.neg (var 0) (var 1)⟩ : ZT 2) = z
  rw [inst2_vars,inst2_vars]

def equalRows (V M : PTm 2) (u q p n v m D N : PTm 1) : ZB :=
  uniform (body (residual V M u q p n v m D N)) one

theorem equalRows_fees (V M : PTm 2) (u q p n v m D N : PTm 1) :
    let R := equalRows V M u q p n v m D N
    ZT.toZ Δ ((fees R one m).val (var 0) (var 1)) =
      ZT.toZ Δ (ZT.ofNat (Syn.shift m) * residual V M u q p n v m D N) := by
  intro R
  have e := Foundations.SignedUniformColumns.total (Γ := Δ)
    (body (residual V M u q p n v m D N)) m one (var 0) (var 1)
  rw [at_shift,body_at] at e
  unfold R equalRows
  ipra_lc [Syn.shift,one,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero] ZT.toZ_eq e

theorem equalRows_exact (V M : PTm 2) (u q p n v m D : PTm 1)
    (hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N)) :
    let P := liftPower m N
    let R := equalRows V M u q p n v m D N
    let b := slotAllowance q p (D*P)
    ZT.toZ Δ (liftAllowance R M u m (D*P) N + ZT.ofNat (Syn.shift v * Syn.shift n * b)) =
      ZT.toZ Δ (-(ZT.ofNat (Syn.shift P)*value (var 0) V)) := by
  intro P R b
  have e := equalRows_fees (Δ := Δ) V M u q p n v m D N
  have f := liftPower_allowance (Syn.shift D) (Syn.shift m)
    (val (var 0) (Syn.shift (pairedOrder q p (num 4)))) hi
  dsimp only at e f
  unfold liftAllowance R b slotAllowance P
  simp only [Syn.shift,PTm.subst_mul,subst_liftPower]
  ipra_lc [Syn.shift,residual,liftPower] e + 𝔞 (Syn.shift v * Syn.shift n)*natEq f

theorem valuation_of_auxiliary (V M : PTm 2) (u n v m : PTm 1) {G : PTm 2} {q p j D : PTm 1}
    (h : Γ ⊢[PRAAx] auxiliaryTest G q p j D N) :
    let R := equalRows V M u q p n v m D N
    Γ ⊢[PRAAx] valuationBounds V G R M u q p n j v m D (liftPower m N) N := by
  intro R
  unfold valuationBounds
  ipra_enter [hi,hl]
  have cap := (h.allOpen.wk.wk.impE hi).impE hl
  have eq := equalRows_exact (N := N) V M u q p n v m D hi
  have bound := slot_of_cap (Syn.shift m) hi cap
  refine .andI ?_ ?_
  · simp only [Syn.shift,subst_liftPower] at eq
    exact zle_congr rfl eq.symm (zle_refl _)
  · unfold slotAllowance
    simp only [Syn.shift,PTm.subst_mul,subst_liftPower]
    exact bound

#print axioms equalRows_fees
#print axioms equalRows_exact
#print axioms valuation_of_auxiliary

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

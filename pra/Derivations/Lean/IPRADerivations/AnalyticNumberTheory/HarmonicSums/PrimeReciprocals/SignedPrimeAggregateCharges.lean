import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateBounds

/-! # Explicit prices of the two aggregate valuation bounds

Each slot pays the dyadic floor and the valuation of the paired order.
The lift prices additionally receive the valuation of their finite
multipliers. The strength of either estimate can therefore be read
without constructing the product of the slot factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.TerminalDeterminantProduct (localBounds)
open GRH.TerminalEmbeddingSource (fees)
open GRH.TerminalGainPrice (at_shift)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalChainVolume (multiplier subst_multiplier value_multiplier)
open RationalFinitePart (regular_family)
open RationalPrimeValuation (nonzero value value_power)
open RationalProductValues (pairedOrder subst_pairedOrder paired_positive)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open Valuation (val)

variable {Γ : List (Fm PTm 1)} {Δ : List (Fm PTm 2)} {M : PTm 2}
  {q p c m n j v u N K J : PTm 1} {a g R : ZB}

def slotAllowance (q p c : PTm 1) : PTm 2 :=
  quo (Syn.shift c) (pw two (var 0)) +
    Syn.shift c * val (var 0) (Syn.shift (pairedOrder q p (num 4)))

def liftAllowance (R : ZB) (M : PTm 2) (u m c N : PTm 1) :=
  (fees R one m).val (var 0) (var 1) + ZT.ofNat (Syn.shift c) *
    RationalProductValues.total (RationalFinitePart.family M) (var 0) (Syn.shift m) (pairT (Syn.shift N) (Syn.shift u))

def pointBounds (a g R : ZB) (M : PTm 2) (u q p n j v m c N : PTm 1) :=
  let b := slotAllowance q p c
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (a.val (var 0) (var 1)) (liftAllowance R M u m c N + ZT.ofNat (Syn.shift v * Syn.shift n * b)) ⋏
    zle (g.val (var 0) (var 1)) (ZT.ofNat (two * Syn.shift j * b)))

theorem orderBase_value (n : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p)) :
    Δ ⊢[PRAAx] nonzero (Syn.shift (orderBase q p n)) ⋏
      ZT.eq (value (var 0) (Syn.shift (orderBase q p n)))
        (ZT.ofNat (Syn.shift n * val (var 0) (Syn.shift (pairedOrder q p (num 4))))) := by
  let d : ChainRatios := ⟨one,one,one,one,one,one⟩
  refine d.fixed_value (H := pairedOrder q p (num 4)) n hl ?_
  simp only [Syn.shift,subst_pairedOrder,PTm.subst_num]
  exact paired_positive (num 4) hq hp

theorem aggregate_volume_charge (R : ZB) (M : PTm 2) (u n v m c N K J : PTm 1)
    (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p)) :
    let A := dyadicFamily K J c
    let table := combine (fees R one m) (A.feeSum n) v
    let correction := multiplier (RationalFinitePart.family M) (orderBase q p n) v m (pairT N u)
    ZT.toZ Δ (table.val (var 0) (var 1) + ZT.ofNat (Syn.shift c) * value (var 0) (Syn.shift correction)) =
      ZT.toZ Δ (liftAllowance R M u m c N + ZT.ofNat (Syn.shift v * Syn.shift n * slotAllowance q p c)) := by
  intro A table correction
  have t := combine_at (Δ := Δ) (fees R one m) (A.feeSum n) v (var 0) (var 1)
  rw [at_shift] at t
  have f := dyadic_fees (Ξ := Δ) K J c n
  have b := orderBase_value n hl hq hp
  have e := value_multiplier (Syn.shift v) hl b.andE₁
    (regular_family M (Syn.shift m) (Syn.shift N) (Syn.shift u))
  unfold liftAllowance slotAllowance correction table
  simp only [Syn.shift,subst_multiplier,subst_pairT]
  ipra_lc [Syn.shift,A] ZT.toZ_eq t + 𝔞 (Syn.shift v)*ZT.toZ_eq f +
    𝔞 (Syn.shift c)*(ZT.toZ_eq e.andE₂ + 𝔞 (Syn.shift v)*ZT.toZ_eq b.andE₂)

theorem aggregate_gamma_charge (j c K J : PTm 1) (hl : Δ ⊢[PRAAx] prime (var 0))
    (hq : Δ ⊢[PRAAx] le two (Syn.shift q)) (hp : Δ ⊢[PRAAx] le two (Syn.shift p)) :
    let A := dyadicFamily K J c
    ZT.toZ Δ ((squareRow A j).val (var 0) (var 1) +
      ZT.ofNat (Syn.shift c) * value (var 0) (Syn.shift (power (orderBase q p j) two))) =
      ZT.toZ Δ (ZT.ofNat (two * Syn.shift j * slotAllowance q p c)) := by
  intro A
  have t := combine_at (Δ := Δ) (A.feeSum j) (A.feeSum j) one (var 0) (var 1)
  rw [at_shift] at t
  have f := dyadic_fees (Ξ := Δ) K J c j
  have b := orderBase_value j hl hq hp
  have e := value_power _ _ two hl b.andE₁
  unfold slotAllowance squareRow
  simp only [Syn.shift,subst_power,two,one,PTm.subst_succ,PTm.subst_zero]
  ipra_lc [Syn.shift,A,two,one,PTm.subst_succ,PTm.subst_zero] ZT.toZ_eq t + 2*ZT.toZ_eq f +
    𝔞 (Syn.shift c)*(ZT.toZ_eq e.andE₂ + 2*ZT.toZ_eq b.andE₂)

theorem point_of_aggregate (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J c) a g R M u q p n j v m c N) :
    Γ ⊢[PRAAx] pointBounds a g R M u q p n j v m c N := by
  unfold pointBounds
  ipra_enter [hi,hl] with [hq,hp]
  have vol := (h.andE₁.allOpen.wk.wk.impE hi).impE hl
  have aux := (h.andE₂.allOpen.wk.wk.impE hi).impE hl
  exact .andI
    (zle_congr rfl (aggregate_volume_charge R M u n v m c N K J hl hq hp) vol)
    (zle_congr rfl (aggregate_gamma_charge j c K J hl hq hp) aux)

theorem aggregate_of_point (K J : PTm 1)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] pointBounds a g R M u q p n j v m c N) :
    Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J c) a g R M u q p n j v m c N := by
  refine .andI ?_ ?_
  · unfold localBounds
    ipra_enter [hi,hl] with [hq,hp]
    have obs := (h.allOpen.wk.wk.impE hi).impE hl
    have eq := aggregate_volume_charge R M u n v m c N K J hl hq hp
    simp only [Syn.shift,subst_multiplier,subst_pairT] at eq
    exact zle_congr rfl eq.symm obs.andE₁
  · unfold localBounds
    ipra_enter [hi,hl] with [hq,hp]
    have obs := (h.allOpen.wk.wk.impE hi).impE hl
    have eq := aggregate_gamma_charge j c K J hl hq hp
    simp only [Syn.shift,subst_power,two,one,PTm.subst_succ,PTm.subst_zero] at eq
    exact zle_congr rfl eq.symm obs.andE₂

theorem point_mono {f k : PTm 1} (hf : Γ ⊢[PRAAx] le n f) (hk : Γ ⊢[PRAAx] le j k)
    (h : Γ ⊢[PRAAx] pointBounds a g R M u q p n j v m c N) :
    Γ ⊢[PRAAx] pointBounds a g R M u q p f k v m c N := by
  unfold pointBounds
  ipra_enter [hi,hl] with [hf,hk]
  have obs := (h.allOpen.wk.wk.impE hi).impE hl
  simp only [Syn.shift] at obs
  refine .andI ?_ ?_
  · ipra_zle zsl obs.andE₁ + sl (mul_le_mul_right (slotAllowance q p c) (mul_le_mul_left (Syn.subst (fun i => var i.succ) v) hf))
  · ipra_zle zsl obs.andE₂ + sl (mul_le_mul_right (slotAllowance q p c) (mul_le_mul_left two hk))

theorem aggregate_mono {f k : PTm 1} (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hf : Γ ⊢[PRAAx] le n f) (hk : Γ ⊢[PRAAx] le j k)
    (h : Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J c) a g R M u q p n j v m c N) :
    Γ ⊢[PRAAx] aggregateBounds (dyadicFamily K J c) a g R M u q p f k v m c N :=
  aggregate_of_point K J hq hp (point_mono hf hk (point_of_aggregate hq hp h))

#print axioms point_of_aggregate
#print axioms aggregate_of_point
#print axioms point_mono
#print axioms aggregate_mono
#print axioms aggregate_volume_charge
#print axioms aggregate_gamma_charge

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeAggregateRatios

/-! # A common power that makes all the prime allowances exact

For ℓ < N, multiplication by 2^N eliminates the floor in the dyadic
term. Multiplication by the lift count m then permits equal division
among the lifts. Neither scaling changes the auxiliary valuation test
after the denominator 2^ℓ has been cleared. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open PolynomialBisection (zle_scale_cancel)
open Primes (prime)
open RationalPrimeValuation (value)
open RationalProductValues (pairedOrder subst_pairedOrder)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ N m P D : PTm n}

def liftPower (m N : PTm n) := m * pw two N

ipra_subst liftPower

theorem liftPower_positive (N : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le one (liftPower m N) :=
  Common.one_le_mul _ _ hm (pw_one_le Common.one_le_two _)

def share (ℓ D b N : PTm n) :=
  D * (pw two (monus N ℓ) + pw two N * b)

private theorem split_dyadic (h : Γ ⊢[PRAAx] lt ℓ N) :
    Γ ⊢[PRAAx] pw two N ≐ pw two ℓ * pw two (monus N ℓ) :=
  (congrPw (.eqRefl two) (eq_add_of_le (le_of_lt h))).eqTrans (pw_add _ _ _)

theorem share_exact (D b : PTm n) (h : Γ ⊢[PRAAx] lt ℓ N) :
    Γ ⊢[PRAAx] pw two ℓ * share ℓ D b N ≐ pw two N * D * (one + pw two ℓ * b) := by
  unfold share
  ipra_rw [split_dyadic h]
  ipra_ring

theorem liftPower_allowance (D m b : PTm n) (h : Γ ⊢[PRAAx] lt ℓ N) :
    let c := D * liftPower m N
    Γ ⊢[PRAAx] quo c (pw two ℓ) + c * b ≐ m * share ℓ D b N := by
  intro c
  have e : Γ ⊢[PRAAx] c ≐ pw two ℓ * (D*m*pw two (monus N ℓ)) := by
    unfold c liftPower
    ipra_rw [split_dyadic h]
    ipra_ring
  have d := Division.quo_eq_mul (Common.pos_of_one_le (pw_one_le Common.one_le_two _)) e
  ipra_rw [d]
  unfold c liftPower share
  ipra_ring

def auxiliaryCap (ℓ j D b : PTm n) (a : ZT n) :=
  zle (-(ZT.ofNat (pw two ℓ)*a)) (ZT.ofNat (two*j*D*(one + pw two ℓ*b)))

theorem cap_of_slot (j b : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] zle (-(ZT.ofNat P*a))
      (ZT.ofNat (two*j*(quo (D*P) (pw two ℓ) + D*P*b)))) :
    Γ ⊢[PRAAx] auxiliaryCap ℓ j D b a := by
  have floor := Division.mul_quo_le (Γ := Γ) (x := D*P)
    (Common.pos_of_one_le (pw_one_le Common.one_le_two ℓ))
  apply zle_scale_cancel hp
  ipra_zle 𝔞 (pw two ℓ)*zsl h + 𝔞 (two*j)*sl floor

theorem slot_of_cap (m : PTm n) {b j : PTm n} {a : ZT n}
    (hi : Γ ⊢[PRAAx] lt ℓ N) (h : Γ ⊢[PRAAx] auxiliaryCap ℓ j D b a) :
    let P := liftPower m N
    Γ ⊢[PRAAx] zle (-(ZT.ofNat P*a))
      (ZT.ofNat (two*j*(quo (D*P) (pw two ℓ) + D*P*b))) := by
  intro P
  unfold auxiliaryCap at h
  ipra_rw [liftPower_allowance D m b hi] using [SignedBlocks.subst_zle,ZT.subst_ofNat]
  change Γ ⊢[PRAAx] zle (-(ZT.ofNat P*a)) (ZT.ofNat (two*j*(m*share ℓ D b N)))
  apply zle_scale_cancel (pw_one_le Common.one_le_two ℓ)
  unfold P liftPower
  ipra_zle 𝔞 (m*pw two N)*zsl h with 𝔞 (two*j*m)*natEq (share_exact D b hi)

def auxiliaryTest (G : PTm 2) (q p j D N : PTm 1) :=
  let ℓ : PTm 2 := var 0
  let H := pairedOrder q p (num 4)
  Fm.all (lt ℓ (Syn.shift N) ⟶ prime ℓ ⟶
    auxiliaryCap ℓ (Syn.shift j) (Syn.shift D) (val ℓ (Syn.shift H)) (value ℓ G))

theorem auxiliary_of_valuation {Γ : List (Fm PTm 1)} {V G M : PTm 2} {R : ZB}
    {u q p f j v m D P N : PTm 1} (hp : Γ ⊢[PRAAx] le one P)
    (h : Γ ⊢[PRAAx] valuationBounds V G R M u q p f j v m D P N) :
    Γ ⊢[PRAAx] auxiliaryTest G q p j D N := by
  unfold auxiliaryTest
  ipra_enter [hi,hl] with [hp]
  have cap := ((h.allOpen.wk.wk.impE hi).impE hl).andE₂
  unfold slotAllowance at cap
  simp only [Syn.shift,PTm.subst_mul,subst_pairedOrder,PTm.subst_num] at cap
  exact cap_of_slot _ _ _ hp cap

#print axioms auxiliary_of_valuation
#print axioms liftPower_positive
#print axioms share_exact
#print axioms liftPower_allowance
#print axioms cap_of_slot
#print axioms slot_of_cap

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

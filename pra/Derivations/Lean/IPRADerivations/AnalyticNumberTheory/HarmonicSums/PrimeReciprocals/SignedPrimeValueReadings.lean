import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalFactorialTail
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeClearedFamily

/-! # Comparing all local observations with a natural fraction

For a constant family of powers, the valuation floor follows from
ordinary rational equality. When the family varies at the primes it
suffices to prove the same lower bound separately at each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open FactorVector (subst_dvd)
open Primes (prime)
open RationalArgmin (rationalEq)
open RationalScalarPowerGaussianEmbedding (power)
open RationalPrimeValuation (nonnegativeTail fraction_tail)
open Products (fact)
open RationalValueClearing (fraction subst_fraction floorAt floor_of_power fraction_size)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A B C D M : PTm 1} {t : PTm 2}

def floorReadings (s : Scale) (t : PTm 2) (C D : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
    floorAt (var 0) (inst2 t (fstT (var 1)) (pairT (var 0) (sndT (var 1))))
      (Syn.shift s.c) (Syn.shift C) (Syn.shift D))

theorem floor_readings_of_power (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (read : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift s.N) ⟶ prime (var 0) ⟶
      rationalEq (inst2 t (fstT (var 1)) (pairT (var 0) (sndT (var 1))))
        (power (fraction (Syn.shift C) (Syn.shift D)) (Syn.shift s.c)))) :
    Γ ⊢[PRAAx] floorReadings s t C D := by
  unfold floorReadings
  ipra_enter [hi,hp] with [hc,hd]
  exact floor_of_power hp hc hd ((read.allOpen.wk.wk.impE hi).impE hp)

theorem cleared_ratio (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd B A) (read : Γ ⊢[PRAAx] floorReadings s t C D) :
    Γ ⊢[PRAAx] clearedValues s t (fraction (A*D) (B*C)) := by
  unfold clearedValues
  ipra_enter [hi,hp] with [ha,hb,hc,hd,div] using [subst_fraction,subst_dvd]
  have value := (read.allOpen.wk.wk.impE hi).impE hp
  exact .andI value.andE₁ (RationalValueClearing.clears hp ha hb hc hd div value)

theorem priced_ratio {m k : PTm 1} (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le one C) (hd : Γ ⊢[PRAAx] le one D)
    (div : Γ ⊢[PRAAx] dvd B A) (read : Γ ⊢[PRAAx] floorReadings s t C D)
    (small : Γ ⊢[PRAAx] lt m s.N) (cover : Γ ⊢[PRAAx] dvd (B*C) (A*D*pw (fact m) k))
    (mesh : Γ ⊢[PRAAx] le (A*D*(B*C)) (pw two M)) :
    let q := fraction (A*D) (B*C)
    Γ ⊢[PRAAx] nonnegativeTail q s.N ⋏ clearedValues s t q ⋏ clearingMesh s t q M := by
  intro q
  have size := fraction_size (A*D) (Common.one_le_mul _ _ hb hc)
  exact .andI (fraction_tail (Common.one_le_mul _ _ ha hd) (Common.one_le_mul _ _ hb hc) small cover)
    (.andI (cleared_ratio ha hb hc hd div read)
      (.orI₂ (le_trans (Common.mul_le_mul size.andE₂ size.andE₁) mesh)))

#print axioms floor_readings_of_power
#print axioms cleared_ratio
#print axioms priced_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

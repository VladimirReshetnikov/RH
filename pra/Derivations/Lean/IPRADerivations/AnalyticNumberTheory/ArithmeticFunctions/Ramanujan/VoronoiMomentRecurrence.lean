import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTranslatedTest
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCoprimeMoments
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiRamifiedMoments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedMomentVanishing
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedScaling

/-! # What vanishing of the floor moments forces

Test with every translated array. If p is invertible modulo N, the
two levels give a recurrence on residues. If p divides N, only the
upper term remains. Neither implication divides by the price. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility (dvd_of_scaled)
open LeanProofs.IPRA.IntOrder (zabs)
open NewtonUnitMatrix (weights weights_supported)
open SignedUnitPermutation (supported params pull pull_supported zeroMoments
  pairing_pull_dvd pairing_dvd)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c e p : PTm n}

def vanishes (y : ZB) (N m c e p z : PTm n) :=
  zeroMoments diffRows y N m (unitData N m c e p) z
ipra_subst vanishes [SignedUnitPermutation.subst_zeroMoments,subst_unitData]

theorem recurrence (y : ZB) (z r : PTm n)
    (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le one p) (cop : Γ ⊢[PRAAx] gcd N p ≐ one)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (high : Γ ⊢[PRAAx] gcd c (p*m) ≐ one)
    (low : Γ ⊢[PRAAx] gcd c m ≐ one)
    (h : Γ ⊢[PRAAx] vanishes y N (p*m) c e p z) :
    let x := testData N e z (amplitude N c e)
    Γ ⊢[PRAAx] dvd (p*m) (zabs ((tests y).val r x -
      ZT.ofNat (pw p e) * (tests y).val (rem (p*r) N) x)) := by
  intro x
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have ht := Common.one_le_mul _ _ hp hm
  have hh := pairing_pull_dvd diffRows y weights N (p*m) (unitData N (p*m) c e p) z (pairT N e) r
    hn ht support (weights_supported N e) h
  have eq := coprime_pairing (pull y) (params N r z)
    (pull_supported y z r (le_trans Common.one_le_two hn) support)
    large he hp cop hm hc pos high low
  refine dvd_of_scaled (K := price N c e)
    (r := ZT.ofNat two * coprimeRemainder (pull y) N m c e p (params N r z))
    (Common.pos_of_one_le ht) ?_ hh
  ipra_zlc [floorPairing,x] eq - tests_at (Γ := Γ) y N e z (amplitude N c e) r +
    𝔞 (pw p e) * tests_next y e z (amplitude N c e) p r hn

theorem ramified_vanishing (y : ZB) (z : PTm n)
    (support : Γ ⊢[PRAAx] supported y N z)
    (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le two p) (div : Γ ⊢[PRAAx] dvd p N)
    (hm : Γ ⊢[PRAAx] le one m) (level : Γ ⊢[PRAAx] dvd p m)
    (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one)
    (h : Γ ⊢[PRAAx] vanishes y N m c e p z) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (amplitude N c e) * test y N e z)) := by
  have hh := pairing_dvd diffRows y weights N m (unitData N m c e p) z (pairT N e)
    hm (weights_supported N e) h
  have eq := ramified_pairing y z support large he hp div hm level hc pos unit
  refine dvd_of_scaled (K := price N c e) (r := ZT.ofNat two * ramifiedRemainder y N m c e p z)
    (Common.pos_of_one_le hm) ?_ hh
  ipra_zlc [floorPairing] eq

#print axioms subst_vanishes
#print axioms recurrence
#print axioms ramified_vanishing

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

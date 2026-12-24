import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TwistedResidueClasses
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitScale

/-! # Descending a compatible signed array from Np^k to N

Pick a unit v above each unit residue. Multiplying x(v) by the
inverse of v^e gives the base coefficient. Compatibility implies
that twisting back recovers every original value modulo p^k. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p u : PTm n}

def descentData (N m p e w : PTm n) := pairT N (pairT m (pairT p (pairT e w)))
ipra_subst descentData [subst_pairT]

def untwist (x : ZB) (m e w v : PTm n) :=
  ZT.ofNat (inverseResidue (pw v e) m) * x.val v w
ipra_subst untwist [ZT.subst_mul,ZT.subst_ofNat,subst_inverseResidue,pw,subst_ap2,ZB.subst_val]

def descended (x : ZB) : ZB := ZB.bundle (k := 4)
  (untwist x (var 2) (var 4) (var 5) (sectionIndex (var 1) (var 2) (var 3) (var 0)))

theorem descended_at (x : ZB) (N m p e w i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((descended x).val i (descentData N m p e w))
      (untwist x m e w (sectionIndex N m p i)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (untwist x (var 2) (var 4) (var 5) (sectionIndex (var 1) (var 2) (var 3) (var 0)))
    i ![N,m,p,e,w]
  rw [subst_untwist,subst_sectionIndex] at h
  exact h

theorem twist_descent (x : ZB) (e w k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] twistCompatible x N (pw p k) e w)
    (hu : Γ ⊢[PRAAx] lt u (N*pw p k)) (uu : Γ ⊢[PRAAx] gcd u (N*pw p k) ≐ one) :
    let m := pw p k
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw u e) *
      (descended x).val (rem u N) (descentData N m p e w) - x.val u w)) := by
  intro m
  let v := sectionIndex N m p (rem u N)
  have lift := section_index k hn hp uu
  have unit : Γ ⊢[PRAAx] gcd v m ≐ one :=
    Gcd.coprime_divisors lift.andE₂.andE₁ (dvd_refl _) (dvd_of_multiple (mul_comm N m))
  have law := compatible_at x e w h hu uu lift.andE₁ lift.andE₂.andE₁ lift.andE₂.andE₂
  refine dvd_congr (zabs_congr ?_) (inverse_unit_scale
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) (coprime_pow_left unit e) law)
  ipra_lc [untwist,v,m] -𝔞 (pw u e) * ZT.toZ_eq (descended_at (Γ := Γ) x N m p e w (rem u N))

#print axioms subst_descentData
#print axioms subst_untwist
#print axioms descended_at
#print axioms twist_descent

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimeLiftBounds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitAction
import IPRADerivations.Core.IntOrder

/-! # Twisted compatibility on the fibres of reduction

For units u,v at level Nm in the same residue class modulo N,
the condition is u^e x(v) ≡ v^e x(u) modulo m. This formulation
uses only the original coefficient array. It does not prescribe
representatives or inverses. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m u v : PTm n}

def twistRow (x : ZB) (N m e w u : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (N*m)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    (rem (var 0) (Syn.shift N) ≐ Syn.shift (rem u N)) ⟶
    dvd (Syn.shift m) (zabs (ZT.ofNat (Syn.shift (pw u e)) * x.val (var 0) (Syn.shift w) -
      ZT.ofNat (pw (var 0) (Syn.shift e)) * x.val (Syn.shift u) (Syn.shift w))))
ipra_subst twistRow [↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2,subst_zabs,ZT.subst_sub,
  ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val]

def twistCompatible (x : ZB) (N m e w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (N*m)) ⟶ (gcd (var 0) (Syn.shift (N*m)) ≐ one) ⟶
    twistRow x (Syn.shift N) (Syn.shift m) (Syn.shift e) (Syn.shift w) (var 0))
ipra_subst twistCompatible [↓Gcd.subst_gcd,subst_twistRow]

theorem compatible_at (x : ZB) (e w : PTm n)
    (h : Γ ⊢[PRAAx] twistCompatible x N m e w)
    (hu : Γ ⊢[PRAAx] lt u (N*m)) (uu : Γ ⊢[PRAAx] gcd u (N*m) ≐ one)
    (hv : Γ ⊢[PRAAx] lt v (N*m)) (uv : Γ ⊢[PRAAx] gcd v (N*m) ≐ one)
    (same : Γ ⊢[PRAAx] rem v N ≐ rem u N) :
    Γ ⊢[PRAAx] dvd m (zabs (ZT.ofNat (pw u e) * x.val v w - ZT.ofNat (pw v e) * x.val u w)) := by
  have row : Γ ⊢[PRAAx] twistRow x N m e w u := by
    unfold twistCompatible at h
    ipra_elim h at u with [hu,uu] using [↓Gcd.subst_gcd,subst_twistRow]
  unfold twistRow at row
  ipra_elim row at v with [hv,uv,same] using [↓Gcd.subst_gcd,dvd,rem,pw,subst_ap2,↓subst_zabs,
    ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val]

def sectionIndex (N m p i : PTm n) := rem (primeLift i N p) (N*m)
ipra_subst sectionIndex [rem,subst_ap2,subst_primeLift]

theorem section_index {p : PTm n} (k : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (uu : Γ ⊢[PRAAx] gcd u (N*pw p k) ≐ one) :
    let v := sectionIndex N (pw p k) p (rem u N)
    Γ ⊢[PRAAx] lt v (N*pw p k) ⋏ (gcd v (N*pw p k) ≐ one) ⋏ (rem v N ≐ rem u N) := by
  intro v
  have base := Euler.cop_rem hn (unit_of_extension uu)
  have lift := prime_lift k hn hp base
  have h := reduce_power_unit hn (le_trans Common.one_le_two hp.andE₁) lift.andE₂.andE₂
  exact .andI h.andE₁ (.andI h.andE₂.andE₁
    (h.andE₂.andE₂.eqTrans (lift.andE₁.eqTrans (Euler.rem_small hn (Euler.rem_lt hn u)))))

#print axioms subst_twistRow
#print axioms subst_twistCompatible
#print axioms compatible_at
#print axioms subst_sectionIndex
#print axioms section_index

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

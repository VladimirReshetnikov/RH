import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiCoefficients
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiLevelSplit

/-! # The translated sum after deleting the multiples of p

Apply the same integral coefficients at levels pm and m. A forward
translation by p avoids computing inverses at the higher level. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open NewtonUnitMatrix (action_linear)
open LeanProofs.IPRA.Division (rem_mul_congr_all rem_idempotent)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m p v : PTm n}

def unitData (N m c e p : PTm n) := pairT N (inputs m c e p)
ipra_subst unitData [subst_inputs]

def unitFloors : ZB := ZB.bundle (k := 4)
  (ZT.ofNat (unitSum (var 1) (var 2) (var 3) (var 4) (var 0) (var 5)))

theorem unitFloors_at (N m c e p a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (unitFloors.val a (unitData N m c e p)) (ZT.ofNat (unitSum N m c e a p)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (ZT.ofNat (unitSum (var 1) (var 2) (var 3) (var 4) (var 0) (var 5))) a ![N,m,c,e,p]
  rw [ZT.subst_ofNat,subst_unitSum] at h
  exact h

private theorem commute (p s v : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rem (s*rem (p*v) N) N ≐ rem (p*rem (s*v) N) N := by
  have nz := Common.pos_of_one_le hn
  refine (rem_mul_congr_all (.eqRefl (rem s N)) (rem_idempotent nz)).eqTrans
    (Prf.eqTrans ?_ (rem_mul_congr_all (.eqRefl (rem p N)) (rem_idempotent nz)).eqSymm)
  exact rem_of_eq (by ipra_ring)

private theorem unit_term (c e s v : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] le one m)
    (unit : Γ ⊢[PRAAx] gcd N p ≐ one) :
    Γ ⊢[PRAAx] ZT.eq
      (ZT.ofNat one * floors.val (rem (s*rem (p*v) N) N) (inputs N (p*m) c e))
      (ZT.ofNat one * unitFloors.val (rem (s*rem (p*v) N) N) (unitData N (p*m) c e p) +
        ZT.ofNat (pw p e) * floors.val (rem (s*v) N) (inputs N m c e)) := by
  have base := (div_mod_at (x := s*v) (Common.pos_of_one_le hn)).andE₂
  have split : Γ ⊢[PRAAx] linearSum N (p*m) c e (rem (s*rem (p*v) N) N) (p*m) ≐
      unitSum N (p*m) c e (rem (s*rem (p*v) N) N) p + pw p e * linearSum N m c e (rem (s*v) N) m := by
    ipra_rw [commute p s v hn] using [subst_linearSum,subst_unitSum]
    exact level_split c e hp hm base unit
  ipra_lc natEq split + ZT.toZ_eq (floors_at (Γ := Γ) N (p*m) c e (rem (s*rem (p*v) N) N)) -
    ZT.toZ_eq (unitFloors_at (Γ := Γ) N (p*m) c e p (rem (s*rem (p*v) N) N)) -
    𝔞 (pw p e) * ZT.toZ_eq (floors_at (Γ := Γ) N m c e (rem (s*v) N))

theorem translate_split (c e v : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hp : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] le one m)
    (unit : Γ ⊢[PRAAx] gcd N p ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (translate floors N e (rem (p*v) N) (inputs N (p*m) c e))
      (translate unitFloors N e (rem (p*v) N) (unitData N (p*m) c e p) +
        ZT.ofNat (pw p e) * translate floors N e v (inputs N m c e)) := by
  have h := action_linear (Γ := Γ) floors unitFloors floors N e (rem (p*v) N) (rem (p*v) N) v
    (inputs N (p*m) c e) (unitData N (p*m) c e p) (inputs N m c e)
    (ZT.ofNat one) (ZT.ofNat one) (ZT.ofNat (pw p e)) (by
      ipra_enter [_hs,_us] with [hn,hp,hm,unit] using [↓Gcd.subst_gcd,subst_inputs,subst_unitData,
        ZT.subst_ofNat,rem,pw,subst_ap2]
      exact unit_term _ _ _ _ hn hp hm unit)
  ipra_zlc [translate] 𝔞 (cofactor N e) * h

#print axioms subst_unitData
#print axioms unitFloors_at
#print axioms translate_split

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

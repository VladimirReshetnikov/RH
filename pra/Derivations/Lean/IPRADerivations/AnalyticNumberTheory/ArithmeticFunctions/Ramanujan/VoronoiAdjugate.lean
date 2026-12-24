import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonAdjugateParity
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiResidue

/-! # The Voronoi congruence acted on by the integral adjugate

The same row acts on the floor sum, the Newton coefficient and its
explicit error. Only the floor sum and the error vary with m. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open NewtonUnitMatrix (action action_linear betaBody betaBody_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m c a : PTm n}

def scale (N c e : PTm n) := fact (succ (succ e)) * succ e * N * pw c e
ipra_subst scale [fact,pw,subst_ap2]

def inputs (N m c e : PTm n) := pairT N (pairT m (pairT c e))
ipra_subst inputs [subst_pairT]

def floors : ZB := ZB.bundle (k := 3)
  (ZT.ofNat (linearSum (var 1) (var 2) (var 3) (var 4) (var 0) (var 2)))

def errors : ZB := ZB.bundle (k := 3)
  (witness (var 1) (var 2) (var 3) (var 4) (var 0))

theorem floors_at (N m c e a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (floors.val a (inputs N m c e)) (ZT.ofNat (linearSum N m c e a m)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 3)
    (ZT.ofNat (linearSum (var 1) (var 2) (var 3) (var 4) (var 0) (var 2))) a ![N,m,c,e]
  rw [ZT.subst_ofNat,subst_linearSum] at h
  exact h

theorem errors_at (N m c e a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (errors.val a (inputs N m c e)) (witness N m c e a) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 3)
    (witness (var 1) (var 2) (var 3) (var 4) (var 0)) a ![N,m,c,e]
  rw [subst_witness] at h
  exact h

private theorem relation (e : PTm n) (ha : Γ ⊢[PRAAx] lt a N)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (scale N c e) * floors.val a (inputs N m c e))
      (ZT.ofNat (difference c e) * betaBody.val a (pairT N e) +
        ZT.ofNat m * errors.val a (inputs N m c e)) := by
  ipra_zlc [scale] 𝔞 (scale N c e) * floors_at (Γ := Γ) N m c e a +
    congruence e ha hm hc pos unit - 𝔞 (difference c e) * betaBody_at (Γ := Γ) N e a -
    𝔞 m * errors_at (Γ := Γ) N m c e a

theorem action_congruence (e v : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] rem c N ≐ rem one N)
    (pos : Γ ⊢[PRAAx] le one c) (unit : Γ ⊢[PRAAx] gcd c m ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (scale N c e) * action floors N e v (inputs N m c e))
      (ZT.ofNat (difference c e) * action betaBody N e v (pairT N e) +
        ZT.ofNat m * action errors N e v (inputs N m c e)) := by
  refine action_linear _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hs,_us] with [hn,hm,hc,pos,unit] using [↓Gcd.subst_gcd,subst_scale,
    subst_difference,subst_inputs,subst_pairT,ZT.subst_ofNat,rem,subst_ap2]
  exact relation _ (div_mod_at (Common.pos_of_one_le hn)).andE₂ hm hc pos unit

#print axioms subst_scale
#print axioms subst_inputs
#print axioms floors_at
#print axioms errors_at
#print axioms action_congruence

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

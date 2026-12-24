import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitMomentShift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedTranslationComposition
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitOrthogonality
import IPRADerivations.Core.InductTactics

/-! # Transporting vanishing of all translated moments

Translate the test array instead of the original array. For a unit
multiplier this permutes the moment indices. A nonunit multiplier
kills a test supported on units. In either case every pairing against
a second supported array vanishes at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.IntOrder (zabs subst_zabs zabs_congr zabs_ofNat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m s r : PTm n}

def zeroMoments (f y : ZB) (N m x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (gcd (var 0) (Syn.shift N) ≐ one) ⟶
    dvd (Syn.shift m) (zabs (moment f y (Syn.shift N) (Syn.shift x) (Syn.shift z) (var 0))))
ipra_subst zeroMoments [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_moment]

theorem zero_at (f y : ZB) (x z : PTm n) (h : Γ ⊢[PRAAx] zeroMoments f y N m x z)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one) :
    Γ ⊢[PRAAx] dvd m (zabs (moment f y N x z s)) := by
  unfold zeroMoments at h
  ipra_elim h at s with [hs,us] using [↓Gcd.subst_gcd,dvd,rem,subst_ap2,subst_zabs,subst_moment]

theorem pairing_dvd (f y b : ZB) (N m x z w : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (supp : Γ ⊢[PRAAx] supported b N w) (h : Γ ⊢[PRAAx] zeroMoments f y N m x z) :
    Γ ⊢[PRAAx] dvd m (zabs (pairing f b y N x w z)) := by
  refine dvd_congr (zabs_congr (ZT.toZ_eq (pairing_symm f y b N x z w)))
    (dvd_dot (moments f y) b N (params N x z) w hm ?_ supp)
  ipra_enter [hs,us] with [h] using [↓Gcd.subst_gcd,subst_params,subst_zeroMoments]
  exact dvd_congr (zabs_congr (ZT.toZ_eq (moments_at f y _ _ _ _))).eqSymm (zero_at f y _ _ h hs us)

private theorem unit_shift (f y : ZB) (x z : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (ur : Γ ⊢[PRAAx] gcd r N ≐ one)
    (h : Γ ⊢[PRAAx] zeroMoments f y N m x z) :
    Γ ⊢[PRAAx] zeroMoments f (pull y) N m x (params N r z) := by
  unfold zeroMoments
  ipra_enter [_hs,us] with [hn,ur,h] using [↓Gcd.subst_gcd,subst_params,subst_zeroMoments]
  refine dvd_congr (zabs_congr (ZT.toZ_eq (moment_pull f y _ _ _ hn ur))).eqSymm ?_
  exact zero_at f y _ _ h (Euler.rem_lt hn _) (quotient_unit hn ur us)

private theorem vanish_product (f y : ZB) (x z i : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (supp : Γ ⊢[PRAAx] supported y N z)
    (off : Γ ⊢[PRAAx] neg (gcd r N ≐ one)) :
    Γ ⊢[PRAAx] ZT.eq ((ZB.dotBody f (pull y)).val i (pairT x (params N r z)))
      (ZT.ofNat zero) := by
  ipra_zlc ZB.dot_at (Γ := Γ) f (pull y) x (params N r z) i +
    ZT.toZ Γ (f.val i x) * nonunit_pull y z i hn supp off

theorem pairing_pull_dvd (f y b : ZB) (N m x z w r : PTm n)
    (hn : Γ ⊢[PRAAx] le two N) (hm : Γ ⊢[PRAAx] le one m)
    (sy : Γ ⊢[PRAAx] supported y N z) (sb : Γ ⊢[PRAAx] supported b N w)
    (h : Γ ⊢[PRAAx] zeroMoments f y N m x z) :
    Γ ⊢[PRAAx] dvd m (zabs (pairing f b (pull y) N x w (params N r z))) := by
  ipra_cases (eq_or_ne (gcd r N) one) as [ur,off] with [hn,hm,sy,sb,h]
  · exact pairing_dvd _ _ _ _ _ _ _ _ hm sb (unit_shift f y x z hn ur h)
  · refine dvd_congr (Prf.eqTrans (zabs_ofNat zero).eqSymm (zabs_congr ?_)) (rem_zero m)
    symm
    unfold pairing ZB.dot
    rw [ZT.toZ_ofNat]
    ipra_simps
    refine ZB.toZ_sum_zero_of_all _ _ _ ?_
    ipra_enter [_hi] with [hn,sy,off] using [subst_pairT,subst_params,subst_supported,↓Gcd.subst_gcd]
    exact vanish_product (moments f b) y _ _ _ hn sy off

#print axioms subst_zeroMoments
#print axioms zero_at
#print axioms pairing_dvd
#print axioms pairing_pull_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

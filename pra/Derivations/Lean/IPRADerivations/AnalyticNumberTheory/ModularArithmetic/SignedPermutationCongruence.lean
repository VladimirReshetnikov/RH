import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitTranslation
import IPRADerivations.DiophantineNumberTheory.Divisibility.SignedSum

/-! # Transport of divisibility under a residue permutation

The two summands can differ by a common factor and a pointwise
multiple of the modulus. No inverse of the factor is required. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedDivisibility
  (dvd_signed_sum dvd_signed_mul dvd_zabs_add)
open LeanProofs.IPRA.IntOrder (zabs zabs_congr subst_zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L t m : PTm n}

private def gapData (L t x K y : PTm n) := pairT L (pairT t (params x K y))
ipra_subst gapData [subst_pairT,subst_params]

private def gap (f g : ZB) : ZB := ZB.bundle (k := 4)
  (f.val (rem (var 2 * var 0) (var 1)) (var 3) - ZT.ofNat (var 4) * g.val (var 0) (var 5))

private theorem gap_at (f g : ZB) (L t x K y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((gap f g).val i (gapData L t x K y))
      (f.val (rem (t*i) L) x - ZT.ofNat K * g.val i y) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 4)
    (f.val (rem (var 2 * var 0) (var 1)) (var 3) - ZT.ofNat (var 4) * g.val (var 0) (var 5))
    i ![L,t,x,K,y]
  simp only [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,
    rem,subst_ap2,Syn.subst_var,Matrix.cons_val,PTm.subst_mul] at h
  exact h

private theorem decompose (f g : ZB) (L t x K y i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat one * (pull f).val i (params L t x))
      (ZT.ofNat K * g.val i y + ZT.ofNat one * (gap f g).val i (gapData L t x K y)) := by
  ipra_zlc pull_at (Γ := Γ) f L t x i - gap_at (Γ := Γ) f g L t x K y i

theorem dvd_permuted_sum (f g : ZB) (x y K : PTm n)
    (hl : Γ ⊢[PRAAx] le one L) (hm : Γ ⊢[PRAAx] le one m)
    (ut : Γ ⊢[PRAAx] gcd t L ≐ one)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      dvd (Syn.shift m) (zabs (f.val (rem (Syn.shift t * var 0) (Syn.shift L)) (Syn.shift x) -
        ZT.ofNat (Syn.shift K) * g.val (var 0) (Syn.shift y)))))
    (hg : Γ ⊢[PRAAx] dvd m (zabs (g.sum L y))) :
    Γ ⊢[PRAAx] dvd m (zabs (f.sum L x)) := by
  have rel := ZB.sum_linear (Γ := Γ) (pull f) g (gap f g) L (params L t x) y (gapData L t x K y)
    (ZT.ofNat one) (ZT.ofNat K) (ZT.ofNat one) (by
      ipra_enter [_hi] using [subst_params,subst_gapData,ZT.subst_ofNat]
      exact decompose f g _ _ _ _ _ _)
  have perm := sum_eq_of_pos (pull f) f (params L t x) x hl ut (by
    ipra_enter [_hi] using [subst_params]
    exact pull_at f _ _ _ _)
  have err := dvd_signed_sum (Γ := Γ) (gap f g) m L (gapData L t x K y) hm (by
    ipra_enter [hi] using [subst_gapData]
    exact dvd_congr (zabs_congr (ZT.toZ_eq (gap_at f g _ _ _ _ _ _))).eqSymm (h.allOpen.wk.impE hi))
  refine dvd_congr (zabs_congr ?_)
    (dvd_zabs_add (Common.pos_of_one_le hm) (dvd_signed_mul _ _ (ZT.ofNat K) hm hg) err)
  ipra_zlc perm - rel

#print axioms dvd_permuted_sum

end LeanProofs.IPRA.AnalyticNumberTheory.SignedUnitPermutation

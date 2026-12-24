import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiOrderIncrements

/-! # A floor increment as a difference of Jacobi order sums

The multiplier t may be unreduced. Reduce it before reflecting, then
multiply both representatives by each unit index. This gives the two
low-bit rows of the signed increment. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open ModularArithmetic (lowBit subst_lowBit)
open SignedUnitPermutation (params subst_params unitDot subst_unitDot unit_dot_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M t u : PTm n}

def lowRows : ZB := ZB.bundle (k := 2)
  (ZT.ofNat (lowBit (var 1) (rem (var 3 * var 0) (var 1)) (var 2)))

theorem low_at (M j t u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (lowRows.val u (params M j t)) (ZT.ofNat (lowBit M (rem (t*u) M) j)) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2)
    (ZT.ofNat (lowBit (var 1) (rem (var 3 * var 0) (var 1)) (var 2))) u ![M,j,t]
  simp only [ZT.subst_ofNat,subst_lowBit,rem,subst_ap2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val] at h
  exact h

def jacobiSum (x : ZB) (t M j w : PTm n) := unitDot lowRows x M (params M j t) w
ipra_subst jacobiSum [subst_unitDot,subst_params]

private theorem low_of_product (j : PTm n) {A : PTm n}
    (prod : Γ ⊢[PRAAx] rem (t*u) M ≐ A) :
    Γ ⊢[PRAAx] ZT.eq (lowRows.val u (params M j t)) (ZT.ofNat (lowBit M A j)) := by
  have h : Γ ⊢[PRAAx] lowBit M (rem (t*u) M) j ≐ lowBit M A j :=
    congrMonus (.eqRefl one) (congrAp2 quoF
      (congrAdd (rem_of_eq (congrMul prod (.eqRefl j))) prod) (.eqRefl M))
  ipra_lc ZT.toZ_eq (low_at (Γ := Γ) M j t u) + natEq h

private theorem step_difference (j : PTm n) (hm : Γ ⊢[PRAAx] le two M)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (stepRows.val u (params M j t))
      (ZT.ofNat one * lowRows.val u (params M j (monus M (rem t M))) +
        -(ZT.ofNat one) * lowRows.val u (params M j (rem t M))) := by
  have ht := Euler.rem_lt hm t
  have reduced := Division.rem_mul_congr_all (Euler.rem_small hm ht) (.eqRefl (rem u M))
  have reflected := (UnitReflection.product hm ht (Euler.cop_rem hm ut) uu).eqTrans
    (congrMonus (.eqRefl M) reduced)
  ipra_zlc [signedStep] step_at (Γ := Γ) M j t u -
    low_of_product j reflected + low_of_product j reduced

theorem increment_difference (x : ZB) (j w : PTm n)
    (hm : Γ ⊢[PRAAx] le two M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (increment x t M j w)
      (jacobiSum x (monus M (rem t M)) M j w - jacobiSum x (rem t M) M j w) := by
  have h := unit_dot_linear (Γ := Γ) stepRows lowRows lowRows x M (params M j t)
    (params M j (monus M (rem t M))) (params M j (rem t M)) w (ZT.ofNat one) (-(ZT.ofNat one)) (by
      ipra_enter [_hu,uu] with [hm,ut] using
        [subst_params,rem,subst_ap2,PTm.subst_monus,↓Gcd.subst_gcd,ZT.subst_neg,ZT.subst_ofNat]
      exact step_difference _ hm ut uu)
  ipra_zlc [increment,jacobiSum,unitDot] h

#print axioms low_at
#print axioms subst_jacobiSum
#print axioms increment_difference

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

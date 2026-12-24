import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiUnitSum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiFloorStep
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedUnitDot

/-! # Increments of translated unit sums

Starting at zero, increasing the multiplier by one adds a signed
carry sum. All indices are evaluated at units, so the opposite
argument is represented by M−A with 0 < A < M. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open SignedUnitPermutation (unitDot unit_dot_zero unit_dot_linear subst_unitDot params subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M t u : PTm n}

def stepRows : ZB := ZB.bundle (k := 2)
  (signedStep (var 1) (rem (var 3 * var 0) (var 1)) (var 2))

theorem step_at (M j t u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (stepRows.val u (params M j t)) (signedStep M (rem (t*u) M) j) := by
  have h := ZB.bundle_at (Γ := Γ) (k := 2)
    (signedStep (var 1) (rem (var 3 * var 0) (var 1)) (var 2)) u ![M,j,t]
  simp only [subst_signedStep,rem,subst_ap2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val] at h
  exact h

def increment (x : ZB) (t M j w : PTm n) := unitDot stepRows x M (params M j t) w
ipra_subst increment [subst_unitDot,subst_params]

private theorem gap_zero (M t u : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (gapRows.val u (params M zero t)) (ZT.ofNat zero) := by
  have div (A : PTm n) : Γ ⊢[PRAAx] quo (A*zero) M ≐ zero :=
    (congrAp2 quoF (mul_zero _) (.eqRefl _)).eqTrans (quo_zero _)
  ipra_lc [floorGap] ZT.toZ_eq (gap_at (Γ := Γ) M zero t u) +
    natEq (div (rem (t*u) M)) - natEq (div (monus M (rem (t*u) M)))

theorem orders_initial (x : ZB) (t M w : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (translatedUnitSum x t M zero w) (ZT.ofNat zero) := by
  refine unit_dot_zero gapRows x M (params M zero t) w ?_
  ipra_enter [_hu,_uu] using [subst_params]
  exact gap_zero _ _ _

theorem unit_argument (hm : Γ ⊢[PRAAx] le two M)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] lt (rem (t*u) M) M ⋏ le one (rem (t*u) M) :=
  .andI (Euler.rem_lt hm _) (Common.one_le_of_pos
    (Euler.pos_of_cop hm (Euler.cop_rem hm (Euler.cop_mul hm ut uu))))

private theorem gap_increment (j : PTm n) (hm : Γ ⊢[PRAAx] le two M)
    (ut : Γ ⊢[PRAAx] gcd t M ≐ one) (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (gapRows.val u (params M (succ j) t))
      (ZT.ofNat one * gapRows.val u (params M j t) + ZT.ofNat one * stepRows.val u (params M j t)) := by
  have range := unit_argument hm ut uu
  ipra_zlc gap_at (Γ := Γ) M (succ j) t u + floor_gap_step j range.andE₁ range.andE₂ -
    gap_at (Γ := Γ) M j t u - step_at (Γ := Γ) M j t u

theorem orders_step (x : ZB) (j w : PTm n)
    (hm : Γ ⊢[PRAAx] le two M) (ut : Γ ⊢[PRAAx] gcd t M ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (translatedUnitSum x t M (succ j) w)
      (translatedUnitSum x t M j w + increment x t M j w) := by
  have h := unit_dot_linear (Γ := Γ) gapRows gapRows stepRows x M (params M (succ j) t)
    (params M j t) (params M j t) w (ZT.ofNat one) (ZT.ofNat one) (by
      ipra_enter [_hu,uu] with [hm,ut] using [subst_params,↓Gcd.subst_gcd,ZT.subst_ofNat]
      exact gap_increment _ hm ut uu)
  ipra_zlc [increment,translatedUnitSum,unitDot] h

#print axioms step_at
#print axioms subst_increment
#print axioms orders_initial
#print axioms unit_argument
#print axioms orders_step

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

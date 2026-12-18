import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedLocal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Core.EvalTactics

/-! # Testing a scaled polynomial at one coefficient

The minimum valuation among nonzero coefficients gives an exact comparison
for any nonzero scalar. When the list is empty or identically zero, every
scalar works. Neither the coefficients nor the scalar need reduced codes. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuation (nonzero value value_multiply subst_nonzero subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b m i C x : PTm n} {z : ZT n}

namespace RationalPrimeValuationOrder

def scanTest (f : PTm 2) (p x m : PTm n) (z : ZT n) :=
  let j := minValScan f p m x
  lt j m ⟶ atLeast p z (inst2 f j x)

ipra_subst scanTest [subst_minValScan,subst_atLeast]

theorem scanTest_at {f : PTm 2} (h : Γ ⊢[PRAAx] scanTest f p x m z)
    (hi : Γ ⊢[PRAAx] lt i m) : Γ ⊢[PRAAx] atLeast p z (inst2 f i x) := by
  unfold atLeast
  ipra_enter [nz] with [h,hi]
  have j := minValScan_nonzero f p m x i hi nz
  have ltj := minValScan_bound f p m x (le_trans (Common.one_le_succ _) hi)
  exact zle_trans ((h.impE ltj).impE j) (minValScan_min f p m x i j hi nz)

end RationalPrimeValuationOrder

namespace RationalWeightedLocal

open RationalPrimeValuationOrder (scanTest subst_scanTest scanTest_at atLeast_zero_of_integral)

theorem weighted_iff_floor (x : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] Fm.iff (weighted p b x) (atLeast p (-(value p b)) x) := by
  refine .andI ?_ ?_
  · unfold atLeast
    ipra_enter [h,hx] with [hp,hb]
    have v := value_multiply _ _ _ hp hb hx
    have e := (atLeast_zero_of_integral hp h).impE v.andE₁
    ipra_zle zsl e with -ZT.toZ_eq v.andE₂
  · ipra_enter [h] with [hp,hb]
    refine RationalPrimeIntegralSum.integral_of_nonnegative _ _ hp (RationalArithmetic.multiply_guard _ _) ?_
    ipra_enter [nz] with [hp,hb,h]
    have hx := (RationalPrimeFactors.factors _ _ nz).andE₂
    have v := value_multiply _ _ _ hp hb hx
    ipra_zle zsl (h.impE hx) with ZT.toZ_eq v.andE₂

private def readEntry : PTm 2 := entry (var 1) (var 0)

private theorem read_at (C i : PTm n) :
    Γ ⊢[PRAAx] inst2 readEntry i C ≐ entry C i := by
  ipra_eval [readEntry]

def fits (p C m : PTm n) (z : ZT n) := scanTest readEntry p C m (-z)

ipra_subst fits [subst_scanTest]

theorem coefficients_iff_fits (C m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] nonzero b) :
    Γ ⊢[PRAAx] Fm.iff (coefficients p b C m) (fits p C m (value p b)) := by
  refine .andI ?_ ?_
  · unfold fits scanTest
    ipra_enter [h,hj] with [hp,hb]
    ipra_rw [read_at] using [subst_atLeast]
    exact (weighted_iff_floor _ hp hb).iffMp (get _ _ _ _ _ h hj)
  · ipra_enter [h] with [hp,hb]
    unfold coefficients
    ipra_enter [hi] with [hp,hb,h] using [subst_prime,subst_nonzero,subst_fits,subst_value]
    apply (weighted_iff_floor _ hp hb).iffMpr
    ipra_rw [← read_at] using [subst_atLeast]
    exact scanTest_at h hi

theorem fits_mono {t : ZT n} (e : Γ ⊢[PRAAx] zle z t)
    (src : Γ ⊢[PRAAx] fits p C m z) : Γ ⊢[PRAAx] fits p C m t := by
  unfold fits scanTest
  ipra_enter [hj] with [e,src]
  exact RationalPrimeValuationOrder.atLeast_mono
    (RationalPrimeValuationOrder.zle_neg e) (src.impE hj)

theorem fits_congr {t : ZT n} (e : Γ ⊢[PRAAx] ZT.eq z t)
    (src : Γ ⊢[PRAAx] fits p C m z) : Γ ⊢[PRAAx] fits p C m t := by
  unfold fits scanTest
  ipra_enter [hj] with [e,src]
  refine RationalPrimeValuationOrder.atLeast_congr_bound (ZT.derive ?_) (src.impE hj)
  rw [ZT.toZ_neg, ZT.toZ_neg, ZT.toZ_eq e]

theorem coefficients_iff_exponent (C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ ZT.eq (value p b) z) :
    Γ ⊢[PRAAx] Fm.iff (coefficients p b C m) (fits p C m z) := by
  have eq := coefficients_iff_fits C m hp hb.andE₁
  exact .andI (.impI (fits_congr hb.andE₂.wk (eq.wk.iffMp .hyp0)))
    (.impI (eq.wk.iffMpr (fits_congr hb.andE₂.eqSymm.wk .hyp0)))

#print axioms RationalPrimeValuationOrder.scanTest_at
#print axioms weighted_iff_floor
#print axioms coefficients_iff_fits
#print axioms fits_mono
#print axioms coefficients_iff_exponent

end RationalWeightedLocal

end LeanProofs.IPRA.Analysis

import IPRADerivations.DiophantineNumberTheory.TwoSquaresValuation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationAdd
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalPrimeNorm
import IPRADerivations.Foundations.FiniteObservations.MetricKernel
import IPRADerivations.Foundations.GuardedTotalization

/-!
# An exact squared-norm valuation at an inert Gaussian prime

For a rational prime congruent to three modulo four, the squared norm
of a nonzero Gaussian rational has twice the signed valuation read
from its common denominator and the nonzero cleared coordinates.
The coefficient of two is the residue degree of the inert prime.
The proof computes the coefficient valuation directly, without a
supplied diagonal matrix profile.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianRationalInertPrimeNorm

open_ipra
open RationalPrimeValuation (value nonzero)
open GaussianRationalMetric (qnormSq)
open GaussianRationalL1 (rawGaussian rawDen)
open GaussianRationalHorner (canonical qzero)
open ComplexLogarithmRemainder (re im)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val cof_eq cof_not_dvd pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (dvd_of_le_val)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (pos_of_eq_mul eq_of_dvd')
open LeanProofs.IPRA.DiophantineNumberTheory.TwoSquaresValuation
  (val_of_decomp val_of_decomp' zero_sq_alg dbl)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_left meet_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinateExponent (p a b : PTm n) : PTm n :=
  sel (eqb a zero) (val p b) (sel (eqb b zero) (val p a) (meet (val p a) (val p b)))

private theorem nonzero_coord {a : PTm n} (h : Γ ⊢[PRAAx] a ≐ succ (pred a)) :
    Γ ⊢[PRAAx] neg (a ≐ zero) :=
  .impI (succ_ne_zero' _ (a := pred a) (h.wk.eqSymm.eqTrans Prf.hyp0))

private theorem coord_skip_left (p a b : PTm n) (h : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] coordinateExponent p a b ≐ val p b := sel_one (eqb_of_eq h)

private theorem coord_skip_right (p a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (h : Γ ⊢[PRAAx] b ≐ zero) :
    Γ ⊢[PRAAx] coordinateExponent p a b ≐ val p a :=
  (sel_zero (eqb_of_ne (nonzero_coord ha))).eqTrans (sel_one (eqb_of_eq h))

private theorem coord_both (p a b : PTm n) (ha : Γ ⊢[PRAAx] a ≐ succ (pred a))
    (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] coordinateExponent p a b ≐ meet (val p a) (val p b) :=
  (sel_zero (eqb_of_ne (nonzero_coord ha))).eqTrans (sel_zero (eqb_of_ne (nonzero_coord hb)))

/-- Divide a coordinate by the common prime power computed from the
two coordinates. The result is the literal integer quotient. -/
def reducedCoordinate (p a b c : PTm n) : PTm n :=
  quo c (pw p (coordinateExponent p a b))

private theorem zero_coordinate_factor (p a b c : PTm n) (h : Γ ⊢[PRAAx] c ≐ zero) :
    Γ ⊢[PRAAx] c ≐ pw p (coordinateExponent p a b) * reducedCoordinate p a b c := by
  let s := pw p (coordinateExponent p a b)
  have z := (congrAp2 quoF h (.eqRefl s)).eqTrans (quo_zero s)
  exact h.eqTrans (((congrMul (.eqRefl s) z).eqTrans (mul_zero s)).eqSymm)

private theorem coordinate_factor_of_le (p a b c : PTm n) (h₂ : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] le (coordinateExponent p a b) (val p c)) :
    Γ ⊢[PRAAx] c ≐ pw p (coordinateExponent p a b) * reducedCoordinate p a b c :=
  eq_of_dvd' (pw_pos' (Common.pos_of_two_le h₂) _) (dvd_of_le_val h₂ h)

private theorem least_coordinate (p a b c : PTm n) (h₂ : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] c ≐ succ (pred c)) (h : Γ ⊢[PRAAx] coordinateExponent p a b ≐ val p c) :
    Γ ⊢[PRAAx] (c ≐ pw p (coordinateExponent p a b) * reducedCoordinate p a b c) ⋏
      neg (dvd p (reducedCoordinate p a b c)) := by
  have e := congrAp2 powF h (.eqRefl p)
  have q := congrAp2 quoF (.eqRefl c) e
  exact .andI ((cof_eq h₂).eqTrans (congrMul e.eqSymm q.eqSymm))
    (.impI (.impE (cof_not_dvd h₂ hc).wk (dvd_congr q.wk Prf.hyp0)))

/-- The computed common prime power divides both coordinates and at
least one of the returned quotients is a unit at p. A zero coordinate
does not require a valuation convention. -/
theorem primitive_coordinates (p a b t : PTm n)
    (h₂ : Γ ⊢[PRAAx] le two p) (he : Γ ⊢[PRAAx] a*a+b*b ≐ t)
    (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) :
    let s := pw p (coordinateExponent p a b)
    let u := reducedCoordinate p a b a
    let v := reducedCoordinate p a b b
    Γ ⊢[PRAAx] (a ≐ s*u) ⋏ (b ≐ s*v) ⋏ (neg (dvd p u) ⋎ neg (dvd p v)) := by
  ipra_cases (zero_or_succ a) as [zeroA,ha] with [h₂,he,ht]
  · have hb := pos_of_eq_mul ht (zero_sq_alg he zeroA).eqSymm
    have y := least_coordinate p a b b h₂ hb (coord_skip_left p a b zeroA)
    exact .andI (zero_coordinate_factor p a b a zeroA) (.andI y.andE₁ (.orI₂ y.andE₂))
  ipra_cases (zero_or_succ b) as [zeroB,hb] with [h₂,ha]
  · have x := least_coordinate p a b a h₂ ha (coord_skip_right p a b ha zeroB)
    exact .andI x.andE₁ (.andI (zero_coordinate_factor p a b b zeroB) (.orI₁ x.andE₂))
  have e := coord_both p a b ha hb
  ipra_cases (le_total (val p a) (val p b)) as [ab,ba] with [h₂,ha,hb,e]
  · have k := e.eqTrans (meet_left ab)
    have x := least_coordinate p a b a h₂ ha k
    have y := coordinate_factor_of_le p a b b h₂ (le_congr k.eqSymm (.eqRefl _) ab)
    exact .andI x.andE₁ (.andI y (.orI₁ x.andE₂))
  · have k := e.eqTrans (meet_right ba)
    have y := least_coordinate p a b b h₂ hb k
    have x := coordinate_factor_of_le p a b a h₂ (le_congr k.eqSymm (.eqRefl _) ba)
    exact .andI x (.andI y.andE₁ (.orI₂ y.andE₂))

/-- The actual two-square valuation is twice the least nonzero
coordinate valuation. A zero coordinate contributes no candidate. -/
theorem sum_of_squares_valuation (p a b t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] par p ≐ one)
    (hi : Γ ⊢[PRAAx] par (half p) ≐ one)
    (he : Γ ⊢[PRAAx] a*a+b*b ≐ t) (ht : Γ ⊢[PRAAx] t ≐ succ (pred t)) :
    Γ ⊢[PRAAx] val p t ≐ two * coordinateExponent p a b := by
  have x := primitive_coordinates p a b t hp.andE₁ he ht
  ipra_cases x.andE₂.andE₂ as [left,right] with
    [hp,ho,hi,he,ht,hx := x.andE₁,hy := x.andE₂.andE₁]
  · exact val_of_decomp hp ho hi he ht hx hy left
  · exact val_of_decomp' hp ho hi he ht hx hy right

def coefficientValuation (p q : PTm n) : ZT n :=
  ⟨coordinateExponent p (zabs (re (rawGaussian q))) (zabs (im (rawGaussian q))), val p (rawDen q)⟩

theorem squared_norm_valuation (p q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ho : Γ ⊢[PRAAx] par p ≐ one)
    (hi : Γ ⊢[PRAAx] par (half p) ≐ one) (hc : Γ ⊢[PRAAx] canonical q)
    (hn : Γ ⊢[PRAAx] neg (q ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero (qnormSq q) ⋏ ZT.eq (value p (qnormSq q)) (ZT.ofNat two * coefficientValuation p q) := by
  let c := coefficientValuation p q
  have pad (x y : PTm n) : Γ ⊢[PRAAx] x ≐ x + zero*y :=
    ((congrAdd (.eqRefl x) (zero_mul y)).eqTrans (add_zero x)).eqSymm
  refine GaussianRationalPrimeNorm.of_components p q (ZT.ofNat two * c) hp hc hn ?_
    ((dbl c.neg).eqSymm.eqTrans (pad _ c.pos))
  intro z a b t he ht
  exact (sum_of_squares_valuation p a b t hp ho hi he ht).eqTrans (pad _ c.neg)

theorem squared_norm_valuation_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (prime (var 0) ⟶ par (var 0) ≐ one ⟶ par (half (var 0)) ≐ one ⟶ canonical (var 1) ⟶
      neg (var 1 ≐ qzero) ⟶ nonzero (qnormSq (var 1)) ⋏
        ZT.eq (value (var 0) (qnormSq (var 1))) (ZT.ofNat two * coefficientValuation (var 0) (var 1))) := by
  refine closeUniv 2 ?_
  ipra_enter [hp,ho,hi,hc,hn]
  exact squared_norm_valuation _ _ hp ho hi hc hn

end LeanProofs.IPRA.Analysis.GaussianRationalInertPrimeNorm

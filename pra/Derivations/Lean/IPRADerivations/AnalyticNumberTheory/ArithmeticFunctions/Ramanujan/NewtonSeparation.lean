import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonPositiveProbes

/-! # Separation for the Newton unit matrix

A nonzero kernel column would attain a positive maximum square at
a unit. The translated tests then vanish at a probe whose sign is
strictly positive. This excludes such a column for every positive
internal degree and every modulus at least six. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Combinatorics.SplitDegrees (degree_cases)
open CyclicRing (subst_times)
open CyclicWeightedDilation (subst_probe)
open RationalArithmetic (subst_multiply)
open RationalDivision (subst_positive)
open RationalSquareMaximum (subst_argmax)
open NewtonNormalized
  (oddWeight_fixed evenWeight_fixed subst_oddWeight subst_evenWeight subst_skew subst_test subst_profile
   profileTests odd_test even_test reject_odd reject_even)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N h e x : PTm n}

theorem trivial_odd (large : Γ ⊢[PRAAx] le (num 6) N)
    (p : Γ ⊢[PRAAx] tests f N (one + two*h) x) :
    Γ ⊢[PRAAx] trivialWeights f N x := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  ipra_cases (maximum_unit (le_trans Common.one_le_two hn) p) as [best,hz] with [large,hn,p]
  · have ut := best.andE₂.andE₁
    have hr := best.andE₂.andE₂
    refine .botE _ (reject_odd hn ut p (oddWeight_fixed hn) ?_)
    unfold profileTests
    ipra_bind j _hj with [large,ut,hr,p] using
      [PTm.subst_num,↓Gcd.subst_gcd,subst_argmax,subst_positive,subst_tests,subst_multiply,
        subst_inst2,subst_test,subst_profile,subst_rationalScale,subst_probe,subst_oddWeight]
    exact odd_test j large ut hr p
  · exact hz

theorem trivial_even (large : Γ ⊢[PRAAx] le (num 6) N)
    (p : Γ ⊢[PRAAx] tests f N (succ (one + two*h)) x) :
    Γ ⊢[PRAAx] trivialWeights f N x := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  ipra_cases (maximum_unit (le_trans Common.one_le_two hn) p) as [best,hz] with [large,hn,p]
  · have ut := best.andE₂.andE₁
    have hr := best.andE₂.andE₂
    refine .botE _ (reject_even hn ut p (evenWeight_fixed hn) ?_)
    unfold profileTests
    ipra_bind j _hj with [large,ut,hr,p] using
      [PTm.subst_num,↓Gcd.subst_gcd,subst_argmax,subst_positive,subst_tests,subst_multiply,
        subst_inst2,subst_test,subst_profile,subst_rationalScale,subst_probe,subst_evenWeight,
        subst_times,subst_skew]
    exact even_test j large ut hr p
  · exact hz

theorem trivial_of_tests (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e)
    (p : Γ ⊢[PRAAx] tests f N e x) : Γ ⊢[PRAAx] trivialWeights f N x := by
  ipra_cases (degree_cases he) as [odd,even] with [large,p]
  · ipra_rw [odd] at p using [subst_tests]
    exact trivial_odd large p
  · ipra_rw [even] at p using [subst_tests]
    exact trivial_even large p

theorem separation (f : PTm 2) (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] separates f N e := by
  unfold separates
  ipra_enter [p] with [large,he] using [PTm.subst_num,subst_tests,subst_trivialWeights]
  exact trivial_of_tests large he p

#print axioms trivial_odd
#print axioms trivial_even
#print axioms trivial_of_tests
#print axioms separation

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

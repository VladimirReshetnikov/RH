import IPRADerivations.Algebra.FiniteAlgebra.CyclicWeightedTest
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonPointwise
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProbeContradiction

/-! # Positivity of every moment test at a maximizing unit

Both signs use the same two distinguished residues. The strict
comparison of the orbit sum is independent of the weights. Only
the nonzero square at the maximum is needed to preserve its sign. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open CyclicRing (times)
open CyclicUnitOrbit (body)
open CyclicWeightedDilation (probe subst_payload positive_probe)
open NewtonUnitMatrix (tests subst_tests)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (positive)
open RationalSquareMaximum (argmax subst_argmax)
open RationalSumAdditivity (addedBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x h : PTm n}

theorem odd_test (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N)
    (ut : Γ ⊢[PRAAx] gcd (argmax f N x) N ≐ one)
    (hr : let a := inst2 f (argmax f N x) x
          Γ ⊢[PRAAx] positive (multiply a a))
    (p : Γ ⊢[PRAAx] tests f N (one + two*h) x) :
    let t := argmax f N x
    Γ ⊢[PRAAx] test N (rationalScale N (inst2 f t x) (probe N (oddWeight N) f t x))
      (profile N j) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  refine positive_probe body (oddWeight N) f (argmax f N x) x (profile N j) (i := one) hn
    (Common.monus_succ_lt N zero (le_trans Common.one_le_two hn)) (orbit_gaps j large).andE₁ hr ?_
  ipra_bind u _hu with [large,ut,p] shifting [j] using
    [PTm.subst_num,↓Gcd.subst_gcd,subst_argmax,subst_tests,subst_multiply,subst_inst2,
      subst_oddValue,subst_oddData,subst_payload,subst_oddWeight,subst_profile]
  exact odd_pointwise j' u large ut p

theorem even_test (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N)
    (ut : Γ ⊢[PRAAx] gcd (argmax f N x) N ≐ one)
    (hr : let a := inst2 f (argmax f N x) x
          Γ ⊢[PRAAx] positive (multiply a a))
    (p : Γ ⊢[PRAAx] tests f N (succ (one + two*h)) x) :
    let t := argmax f N x
    let A := rationalScale N (inst2 f t x) (probe N (evenWeight N) f t x)
    Γ ⊢[PRAAx] test N (times N A (skew N)) (profile N j) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have h1 := le_trans Common.one_le_two hn
  refine test_factor (Y := evenInput N j) h1 (.eqRefl _) ?_
  refine positive_probe (addedBody body body) (evenWeight N) f (argmax f N x) x (evenInput N j)
    (i := one) hn (Common.monus_succ_lt N zero h1) (orbit_gaps j large).andE₂ hr ?_
  ipra_bind u _hu with [large,ut,p] shifting [j] using
    [PTm.subst_num,↓Gcd.subst_gcd,subst_argmax,subst_tests,subst_multiply,subst_inst2,
      subst_evenValue,subst_evenData,subst_payload,subst_evenWeight,subst_evenInput]
  exact even_pointwise j' u large ut p

#print axioms odd_test
#print axioms even_test

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

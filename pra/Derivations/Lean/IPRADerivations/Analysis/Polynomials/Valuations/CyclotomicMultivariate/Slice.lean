import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Validity

/-!
# The current valuation as a target for the next substitution

Each row of the univariate problem uses the actual current cost of
the multivariate polynomial. The same slice reads its new value
after the selected root is appended to the common history.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicAverage (admissible)
open CyclotomicPowers (evaluate)
open RationalCyclotomicLattice (action localValue subst_localValue valid_of_action)
open RationalMatrixHorner (input integral point subst_point)
open RationalMatrixHorner.Multivariate (value subst_value slice subst_slice integralPolynomial
  subst_integralPolynomial bounded subst_bounded outside gauge_slice slice_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H P X s d N R S j t r L : PTm n}

def valid (p U m H P X s d N r L : PTm n) :=
  bounded P s d N ⋏ integralPolynomial p m P d ⋏ initial p U m H X s r L
ipra_subst valid [subst_bounded,subst_integralPolynomial,subst_initial]

def row (p U m H P X s d N R j t : PTm n) :=
  slice m P (points p U m H X s R j t) s d N (coordinate s t)
ipra_subst row [subst_slice,subst_points,subst_coordinate]

def target (p U m H P X s d R j t : PTm n) :=
  localValue p U m H (value m P (points p U m H X s R j t) s d)
ipra_subst target [subst_localValue,subst_value,subst_points]

theorem old_slice (R j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] valid p U m H P X s d N r L) (ht : Γ ⊢[PRAAx] lt t s) :
    let Y := row p U m H P X s d N R j t
    let A := entry X (coordinate s t)
    Γ ⊢[PRAAx] integral input p m N Y ⋏ admissible p U m H r L A ⋏
      valLE (localValue p U m H (point m N Y A N)) (target p U m H P X s d R j t) := by
  have x := a.andE₂.andE₂
  have c := a.andE₂.andE₁
  have y := integral_points R j t hp u x
  have k := coordinate_lt ht
  have b := later_points R j hp u x k (le_congr (coordinate_twice ht).eqSymm (.eqRefl _) (le_refl _))
  have o : Γ ⊢[PRAAx] outside (points p U m H X s R j t) (points p U m H X s R j t)
      s (coordinate s t) := .allI (.impI (.impI (.eqRefl _)))
  have e := gauge_slice (valid_of_action hp u) hN a.andE₁ c y y o b k
  refine .andI (slice_integral _ _ hp c y) (.andI (initial_at x k) ?_)
  ipra_rw [← current_old p U m H X R j ht] using [subst_valLE,subst_localValue,subst_point]
  exact e.andE₂

theorem new_slice (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] valid p U m H P X s d N r L) (ht : Γ ⊢[PRAAx] lt t s)
    (e : Γ ⊢[PRAAx] extendsThrough R S t) :
    Γ ⊢[PRAAx] valEq (target p U m H P X s d S j (succ t))
      (evaluate p U m H N (row p U m H P X s d N R j t) (chosen p U m H S t) j) := by
  have x := a.andE₂.andE₂
  have k := coordinate_lt ht
  have l := le_congr (coordinate_twice ht).eqSymm (.eqRefl _) (le_of_lt (le_refl (succ t)))
  have b := later_points S j hp u x k l
  have z := gauge_slice (valid_of_action hp u) hN a.andE₁ a.andE₂.andE₁ (integral_points R j t hp u x)
    (integral_points S j (succ t) hp u x) (off_coordinate p U m H X j s e) b k
  ipra_rw [current_new p U m H X S j ht] at z using [subst_valEq,RationalLatticeDivisibility.subst_gauge,
    subst_point]
  exact z

#print axioms old_slice
#print axioms new_slice

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

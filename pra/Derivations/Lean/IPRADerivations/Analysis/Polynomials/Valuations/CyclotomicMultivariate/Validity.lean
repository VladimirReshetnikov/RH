import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Update
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Integral

/-!
# Admissible points throughout the history of substitutions

All mixed points are integral. The coordinate currently being
changed commutes with every later coordinate, both before and
after the substitution. This is independent of the order and
radius tests on the recorded roots.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicAverage (admissible subst_admissible)
open CyclotomicPowers (argument_integral argument_commutes)
open RationalCyclicAction (commutes subst_commutes difference subst_difference)
open RationalCyclotomicLattice (action subst_action)
open RationalMatrixAlgebra
open RationalMatrixHorner.Multivariate (integralPoint later)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H X s R j t i k r L : PTm n}

def initial (p U m H X s r L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶ admissible (Syn.shift p) (Syn.shift U) (Syn.shift m)
    (Syn.shift H) (Syn.shift r) (Syn.shift L) (entry (Syn.shift X) (var 0)))
ipra_subst initial [subst_admissible,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem initial_at (a : Γ ⊢[PRAAx] initial p U m H X s r L) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] admissible p U m H r L (entry X i) := by
  ipra_elim a at i with [hi] using [initial,subst_admissible,subst_entry]

private theorem point_valid (R j t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) (a : Γ ⊢[PRAAx] initial p U m H X s r L)
    (hi : Γ ⊢[PRAAx] lt i s) :
    let Y := points p U m H X s R j t
    Γ ⊢[PRAAx] integralRect p (entry Y i) m m ⋏ commutes (entry Y i) (difference U m) m := by
  ipra_cases lt_or_le (coordinate s i) t as [past,future] with [hp,u,a,hi]
  · ipra_rw [point_new _ _ _ _ _ _ _ hi past] using [subst_integralRect,subst_commutes]
    exact .andI (argument_integral _ _ _ hp u) (argument_commutes _ _ _ _ _ _ _)
  · ipra_rw [point_old _ _ _ _ _ _ _ hi future] using [subst_integralRect,subst_commutes]
    have e := initial_at a hi
    exact .andI e.andE₁ e.andE₂.andE₁

theorem integral_points (R j t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) (a : Γ ⊢[PRAAx] initial p U m H X s r L) :
    Γ ⊢[PRAAx] integralPoint p m (points p U m H X s R j t) s := by
  unfold integralPoint
  ipra_enter [hi] with [hp,u,a] using [subst_prime,subst_action,subst_initial,subst_integralRect,
    subst_entry,subst_points]
  exact (point_valid _ _ _ hp u a hi).andE₁

private theorem commuting_pair (R j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) (a : Γ ⊢[PRAAx] initial p U m H X s r L)
    (hk : Γ ⊢[PRAAx] lt k s) (done : Γ ⊢[PRAAx] le (coordinate s k) t)
    (hi : Γ ⊢[PRAAx] lt i s) (lt : Γ ⊢[PRAAx] lt k i) :
    let Y := points p U m H X s R j t
    Γ ⊢[PRAAx] commutes (entry Y k) (entry Y i) m := by
  have past := lt_of_lt_of_le (coordinate_anti hi lt) done
  ipra_rw [point_new _ _ _ _ _ _ _ hi past] using [subst_commutes]
  exact commute_argument _ _ _ _ _ (point_valid R j t hp u a hk).andE₂

theorem later_points (R j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) (a : Γ ⊢[PRAAx] initial p U m H X s r L)
    (hk : Γ ⊢[PRAAx] lt k s) (done : Γ ⊢[PRAAx] le (coordinate s k) t) :
    Γ ⊢[PRAAx] later m (points p U m H X s R j t) s k := by
  unfold later
  ipra_enter [hi,lt] with [hp,u,a,hk,done] using [subst_prime,subst_action,subst_initial,
    subst_coordinate,subst_commutes,subst_entry,subst_points]
  exact commuting_pair _ _ hp u a hk done hi lt

#print axioms initial_at
#print axioms integral_points
#print axioms later_points

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

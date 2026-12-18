import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Translation.Evaluation
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupRing
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Norm

/-!
# Reading the specialization bound as a group-ring valuation

Translate each group-ring row by I before root selection. The
translation is integral and its evaluation has the same lattice
gauge as the group polynomial at I+X. At a substituted point the
latter is the actual sum of the twisted character values.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open CyclotomicPowers (argument_integral)
open RationalBlockTriangular (integralRect_matAdd)
open RationalCyclotomicLattice (action subst_action localValue subst_localValue valid_of_action)
open RationalLatticeDivisibility (gauge_congr)
open RationalMatrixAlgebra
open RationalMatrixHorner.Multivariate (bounded integralPolynomial integralPoint integralPoint_at
  value_integral increment subst_increment increment_at)
open RationalMatrixHorner.Multivariate.Translation (shifted width stage_bounded stage_integral value_shifted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H P X s d N r L R j C : PTm n}

def sourceCost (p U m H P X s d : PTm n) := cost p U m H P (increment m X s s) s d
ipra_subst sourceCost [subst_cost,subst_increment]

def groupCost (p U m H P s d R j : PTm n) := localValue p U m H (groupValue p U m H P s d R j)
ipra_subst groupCost [subst_localValue,subst_groupValue]

theorem valid_shifted (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (a : Γ ⊢[PRAAx] valid p U m H P X s d N r L) :
    Γ ⊢[PRAAx] valid p U m H (shifted m P s d N) X s (width d N s) N r L :=
  .andI (stage_bounded _ _ hN a.andE₁) (.andI (stage_integral _ _ hp hN a.andE₂.andE₁)
    a.andE₂.andE₂)

theorem integral_initial (a : Γ ⊢[PRAAx] initial p U m H X s r L) :
    Γ ⊢[PRAAx] integralPoint p m X s := by
  unfold integralPoint
  ipra_enter [hi] with [a] using [subst_initial,subst_integralRect,subst_entry]
  exact (initial_at a hi).andE₁

theorem integral_substitution (s R j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] action p U m H) :
    Γ ⊢[PRAAx] integralPoint p m (substitution p U m H s R j) s := by
  unfold integralPoint
  ipra_enter [hi] with [hp,u] using [subst_prime,subst_action,subst_integralRect,
    subst_entry,subst_substitution]
  ipra_rw [substitution_at _ _ _ _ _ _ hi] using [subst_integralRect]
  exact argument_integral _ _ _ hp u

theorem integral_increment (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralPoint p m X s) :
    Γ ⊢[PRAAx] integralPoint p m (increment m X s s) s := by
  unfold integralPoint
  ipra_enter [hi] with [hp,a] using [subst_prime,RationalMatrixHorner.Multivariate.subst_integralPoint,
    subst_integralRect,subst_entry,subst_increment]
  ipra_rw [increment_at _ _ hi] using [subst_integralRect]
  exact integralRect_matAdd _ _ _ _ _ hp (integralRect_identityMat _ _ hp) (integralPoint_at a hi)

theorem shifted_cost (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] bounded P s d N)
    (c : Γ ⊢[PRAAx] integralPolynomial p m P d) (x : Γ ⊢[PRAAx] integralPoint p m X s) :
    Γ ⊢[PRAAx] valEq (cost p U m H (shifted m P s d N) X s (width d N s))
      (sourceCost p U m H P X s d) :=
  gauge_congr (valid_of_action hp u) (value_integral hp (stage_integral s s hp hN c) x)
    (value_integral hp c (integral_increment hp x)) (value_shifted m X hN a)

theorem group_estimate (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] valid p U m H P X s d N r L)
    (e : Γ ⊢[PRAAx] estimate p U m H (shifted m P s d N) X s (width d N s) R j C) :
    Γ ⊢[PRAAx] valLE (groupCost p U m H P s d R j)
      (valAdd (sourceCost p U m H P X s d) (valFin one C)) := by
  have b := shifted_cost hp u hN a.andE₁ a.andE₂.andE₁ (integral_initial a.andE₂.andE₂)
  have q := shifted_cost hp u hN a.andE₁ a.andE₂.andE₁ (integral_substitution s R j hp u)
  unfold groupCost
  ipra_rw [groupValue_eq] using [subst_valLE,subst_localValue]
  exact valLE_trans q.andE₂ (valLE_trans e (valAdd_mono b.andE₁ (valLE_refl _)))

#print axioms valid_shifted
#print axioms integral_initial
#print axioms integral_substitution
#print axioms integral_increment
#print axioms shifted_cost
#print axioms group_estimate

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

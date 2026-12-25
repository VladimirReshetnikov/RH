import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianApproximateNthRoot
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedPowerProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerProducts

/-! # A bounded approximate radical at each cyclotomic label -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.ReducedResidues (label subst_label)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianApproximateNthRoot (radical subst_radical radical_distance radical_bounded)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power)
open GaussianRationalRoundedPower (power_bound_below)
open TerminalVacuumCyclotomicCompactTrace (compactTerm)
open TerminalVacuumCyclotomicComputedProduct (observationCap observation_bound)
open TerminalVacuumCyclotomicMultiplication (observation coefficients)
open TerminalVacuumCyclotomicPowers (cap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P j Q s : PTm n}

def radius (P A : PTm n) := observationCap (coefficients A (phi P)) (pred (phi P))

def root (N P A p j Q : PTm n) := radical N (observation A (phi P) p P (label P j)) Q

def powerCap (N P A : PTm n) := pw (radius P A + two) N

ipra_subst radius [observationCap,subst_coefficients,phi,PTm.subst_pred,
  TerminalVacuumCyclotomicCofactorCap.subst_coefficientCap,cap,pw,PTm.subst_num]
ipra_subst root [subst_radical,subst_observation,subst_label,phi]
ipra_subst powerCap [pw,subst_radius,two]

theorem compact_bound (p b j : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] bounded (compactTerm p P b j) cap one :=
  root_sample_bounded p P _ hP (le_of_lt (div_mod_at (x := b*label P j) (Common.pos_of_one_le hP)).andE₂)

theorem observation_radius (A p : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hj : Γ ⊢[PRAAx] lt j (phi P)) :
    Γ ⊢[PRAAx] bounded (observation A (phi P) p P (label P j)) (radius P A) one := by
  have h := le_trans (Common.one_le_succ j) hj
  exact observation_bound (coefficients A (phi P)) (pred (phi P)) p P (label P j)
    ((GaussianPolynomialMonicCompanion.values_length _ _ _).eqTrans (Common.pos_of_one_le h)) hP

theorem root_residual (P A p j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] distanceBounded (power (root N P A p j Q) N)
      (observation A (phi P) p P (label P j)) one Q :=
  radical_distance _ hN hQ

theorem root_power (A p : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hj : Γ ⊢[PRAAx] lt j (phi P)) (hs : Γ ⊢[PRAAx] lt s N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (power (root N P A p j Q) s) (powerCap N P A) one := by
  have hN := le_trans (Common.one_le_succ s) hs
  have r := radical_bounded hN (observation_radius A p hP hj) hQ
  exact power_bound_below r (le_trans Common.one_le_two (le_add_left two _)) hs

#print axioms subst_radius
#print axioms subst_root
#print axioms subst_powerCap
#print axioms compact_bound
#print axioms observation_radius
#print axioms root_residual
#print axioms root_power

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

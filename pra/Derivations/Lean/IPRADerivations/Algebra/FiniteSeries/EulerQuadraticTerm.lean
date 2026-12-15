import IPRADerivations.Algebra.FiniteSeries.EulerDerivativeWeights
import IPRADerivations.Algebra.FiniteSeries.UnitReduction
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeriesEvaluation
import IPRADerivations.Algebra.FiniteSeries.WordHomogeneous
import IPRADerivations.Algebra.FiniteSeries.Indeterminate

/-! # The Euler multiplier on a quadratic term in a linear form -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem euler_quadratic [ModularCoefficients] (q F R S d L h Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hZ : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear q F d L Z) :
    let N := wordLength d L
    let Q := quadraticTerm q F R S N h Z
    Γ ⊢[PRAAx] wordEuler q F d L Q ≐ jetScale q F N two Q := by
  have pos := le_trans Common.one_le_two hq
  refine (word_euler_act _ _ _ _ _ _ _ _ pos hF).eqTrans ?_
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (word_linear_power _ _ _ _ _ _ _ _ hq hF hR hZ linear)).eqTrans
    (jet_act_scale _ _ _ _ _ _ _ _ pos hF)

theorem quadratic_derivative [ModularCoefficients] [UnitReduction] (p k F R S d L h Z : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) (pw p k) F (wordLength d L) Z)
    (linear : Γ ⊢[PRAAx] wordLinear (pw p k) F d L Z)
    (hom : Γ ⊢[PRAAx] wordHomogeneous (pw p k) F d L one Z) :
    let q := pw p k
    let N := wordLength d L
    let Q := quadraticTerm q F R S N h Z
    Γ ⊢[PRAAx] clearedDerivative p k F R S (coeffUnit q F R S) d L Q ≐ jetScale q F N (p * two) Q := by
  intro q N Q
  have pos := le_trans Common.one_le_two hq
  have e := (word_euler_congr q F d L (offset_linear_act_power q F R S d L p h Z two hq hF hR supp hom)).eqTrans
    (euler_quadratic _ _ _ _ _ _ _ _ hq hF hR supp linear)
  refine (order_derivative_eq _ _ _ _ _ _ _ _ _ hp).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_scale_comp _ _ _ _ _ _ pos)
  refine jet_scale_congr _ _ _ (.eqRefl _) ?_
  refine (jet_act_congr _ _ _ _ _ (coeff_unit_power _ _ _ _ _ hq hF hR) e).eqTrans ?_
  refine (jet_act_scale _ _ _ _ _ _ _ _ pos hF).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) ?_)
  exact (jet_const_mul _ _ _ _ _ _ _ pos).eqSymm.eqTrans
    ((jet_mul_comm _ _ _ _ _ _ _ pos hF).eqTrans (jet_action_unit_right _ _ _ _ _ _ _ hq hF hR))

#print axioms euler_quadratic
#print axioms quadratic_derivative

end LeanProofs.IPRA.Algebra.FiniteSeries

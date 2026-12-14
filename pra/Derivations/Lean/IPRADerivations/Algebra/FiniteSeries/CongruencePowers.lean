import IPRADerivations.Algebra.FiniteSeries.CongruenceSupport

/-! # Scalar multiples and powers of series supported on residue classes

Scaling preserves each class. Arbitrary powers of a series supported on
multiples of the modulus stay supported on those multiples. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem congruence_support_scale (q F N m a c A : PTm n)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m a A) :
    Γ ⊢[PRAAx] congruenceSupport q F N m a (jetScale q F N c A) := by
  unfold congruenceSupport
  ipra_enter [hi,diff] with [hA] using [subst_congruenceSupport,subst_jetScale]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (congruence_support_at _ _ _ _ _ _ _ hA hi diff)).eqTrans
    (scalar_zero_vec _ _ _)

theorem congruence_support_unit (q F R S N m : PTm n) :
    Γ ⊢[PRAAx] congruenceSupport q F N m zero (jetUnit q F R S N) := by
  unfold congruenceSupport
  ipra_enter [hi,diff] using [subst_jetUnit]
  refine (sequence_decode constantBody hi).eqTrans ?_
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [diff]
  · exact .botE _ (diff.impE (congrAp2 remF z (.eqRefl _)))
  · ipra_rw [s,constant_succ] using [subst_inst2]

theorem congruence_support_power_zero (q F R S N m A e : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hA : Γ ⊢[PRAAx] congruenceSupport q F N m zero A) :
    Γ ⊢[PRAAx] congruenceSupport q F N m zero (jetPower q F R S N A e) := by
  ipra_binduct e using [subst_congruenceSupport,subst_jetPower]
  · ipra_rw [jet_power_zero] using [subst_congruenceSupport]
    exact congruence_support_unit _ _ _ _ _ _
  · ipra_step [ih] with [hm,hA] using [subst_congruenceSupport,subst_jetPower]
    ipra_scope i sh Δ shifting [R,S]
    have h := congruence_support_mul _ _ R' S' _ _ _ _ _ _ hm ih hA
    ipra_rw [add_zero] at h using [subst_congruenceSupport]
    ipra_rw [jet_power_succ] using [subst_congruenceSupport]
    exact h

#print axioms congruence_support_scale
#print axioms congruence_support_unit
#print axioms congruence_support_power_zero

end LeanProofs.IPRA.Algebra.FiniteSeries

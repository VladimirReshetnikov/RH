import IPRADerivations.Algebra.DividedPowers.ProjectedVelocity
import IPRADerivations.Algebra.DividedPowers.OrdinaryInverseSupport
import IPRADerivations.Algebra.FiniteSeries.CongruenceAction
import IPRADerivations.Algebra.FiniteSeries.EvaluationFixed

/-! # Integral projected differentials

For the velocity polynomial B of the selected parameter put ω = B⁻¹.
It is supported in class zero and has constant coefficient one.
Use the signed convention χ = −[L]_{p−1} ω, so multiplying by B
recovers the negative of the indicated part of the outer X coordinate.
Both product identities hold on the finite tables themselves. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open OrdinaryRing
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def projectedOmega (q D I R S d a E : PTm n) :=
  inverseUnit q D R S (succ d) (projectedVelocity q D I R S d a E)
omit [Coefficients] in
ipra_subst projectedOmega [subst_inverseUnit,subst_projectedVelocity]

def projectedChi (q p D I R S d a E : PTm n) :=
  jetScale q D (succ d) (pred q) (jetMul q D R S (succ d)
    (congruencePart q D (succ d) I (pred p) (projectedX q D R S d a E))
    (projectedOmega q D I R S d a E))
omit [Coefficients] in
ipra_subst projectedChi [subst_jetScale,subst_jetMul,subst_congruencePart,subst_projectedX,subst_projectedOmega]

variable [ModularCoefficients]

omit [ModularCoefficients] in
theorem projected_omega_initial (q D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] entry (projectedOmega q D I R S d a E) zero ≐ coeffUnit q D R S :=
  inverse_unit_initial ⟨q,D,R,S,succ d,hq,hD,hR⟩ _ (Common.one_le_succ d)
    (projected_velocity_initial _ _ _ _ _ _ _ _ hq hD hR hd he)

theorem projected_omega_mul (q D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] jetMul q D R S (succ d) (projectedOmega q D I R S d a E)
      (projectedVelocity q D I R S d a E) ≐ jetUnit q D R S (succ d) :=
  inverse_unit_mul ⟨q,D,R,S,succ d,hq,hD,hR⟩ _ (Common.one_le_succ d)
    (projected_velocity_initial _ _ _ _ _ _ _ _ hq hD hR hd he)

omit [ModularCoefficients] in
theorem projected_omega_support (q D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] congruenceSupport q D (succ d) I zero (projectedOmega q D I R S d a E) :=
  inverse_unit_support ⟨q,D,R,S,succ d,hq,hD,hR⟩ _ _ hI (congruence_part_support _ _ _ _ _ _)

omit [ModularCoefficients] in
theorem projected_chi_support (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hI : Γ ⊢[PRAAx] le one I) :
    Γ ⊢[PRAAx] congruenceSupport q D (succ d) I (pred p) (projectedChi q p D I R S d a E) := by
  have h := congruence_support_mul _ _ R S _ _ _ _ _ _ hI
    (congruence_part_support _ _ _ _ (pred p) (projectedX q D R S d a E))
    (projected_omega_support q D I R S d a E hq hD hR hI)
  ipra_rw [add_zero] at h using [subst_congruenceSupport]
  exact congruence_support_scale _ _ _ _ _ _ _ h

theorem projected_chi_mul (q p D I R S d a E : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D)) (hd : Γ ⊢[PRAAx] le one d)
    (he : Γ ⊢[PRAAx] jetVanish q D (succ d) E two) :
    Γ ⊢[PRAAx] jetMul q D R S (succ d) (projectedChi q p D I R S d a E)
      (projectedVelocity q D I R S d a E) ≐ jetScale q D (succ d) (pred q)
        (congruencePart q D (succ d) I (pred p) (projectedX q D R S d a E)) := by
  have pos := le_trans Common.one_le_two hq
  have inv := projected_omega_mul q D I R S d a E hq hD hR hd he
  refine (jet_scale_mul _ _ _ _ _ _ _ _ pos).eqTrans (jet_scale_congr _ _ _ (.eqRefl _) ?_)
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hD hR).eqTrans ?_
  refine (jet_mul_congr _ _ _ _ _ (.eqRefl _) inv).eqTrans ?_
  refine (jet_mul_comm _ _ _ _ _ _ _ pos hD).eqTrans ((jet_const_mul _ _ _ _ _ _ _ pos).eqTrans ?_)
  exact congruence_part_action_fixed _ _ _ _ _ _ _ _ _ (eval_jet_fixed _ _ _ _ _ _ _ _ hq hD hR)

#print axioms subst_projectedOmega
#print axioms subst_projectedChi
#print axioms projected_omega_initial
#print axioms projected_omega_mul
#print axioms projected_omega_support
#print axioms projected_chi_support
#print axioms projected_chi_mul

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared

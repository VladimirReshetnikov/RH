import IPRADerivations.Algebra.FiniteAlgebra.Monic.BasisProjection
import IPRADerivations.Algebra.FiniteSeries.SubstitutionHom
import IPRADerivations.Algebra.FiniteSeries.SumNormalization
import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly

/-! # Recovering the low coefficients of a monic substitution

The generator relation replaces the leading power by `Z − Low`. Thus
the signed low coefficients of its monic polynomial are `Low − Z`. The
comparison is valid for any reduced vector `Z`. A scalar changes only
the constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basis_at project_at)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (generatorRelation generator_relation_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalar_vector_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueAdd (sum_vector_at)
open MonicCoefficients (generator_vector unit_basis)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

omit [ModularCoefficients] in
/-- Reading the lower coefficients of the monic polynomial that encodes
a replacement vector gives its additive inverse. -/
theorem monic_word_relation_neg (q F B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) :
    let R := generatorRelation q F B
    Γ ⊢[PRAAx] coeffScale q F (pred q) (monicWordSeq q F R (succ F)) ≐ coeffScale q F one B := by
  intro R
  let M := monicWordSeq q F R (succ F)
  have pos := le_trans Common.one_le_two hq
  have rel := monic_word_seq_generator_relation q F R (succ F) pos (le_refl (succ F))
    (generator_relation_lt q F B pos)
  have scale : Γ ⊢[PRAAx] coeffScale q F (pred q) M ≐ residueVector q F M := by
    rw [CoordinateCoefficients.coordinate_scale]
    exact .eqRefl _
  refine (coeff_scale_one_scale q F (pred q) M pos).eqSymm.eqTrans ?_
  refine (scalar_right_congr q F one scale).eqTrans ?_
  refine (generator_vector q F zero _ hq hF).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (generator_vector q F zero B hq hF)
  ipra_rw [rel] using [subst_coeffPower]

/-- `f^D = Z + M` below the leading degree, where `M` is the monic
polynomial of the substitution. -/
theorem monic_substitution_low (q F N A D Z : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hFN : Γ ⊢[PRAAx] le F N)
    (hZ : Γ ⊢[PRAAx] coeffScale q F one Z ≐ Z) :
    let R := generatorRelation q F (substitutionVector q F N A D Z)
    Γ ⊢[PRAAx] coeffScale q F one (scalarPow N A D) ≐
      coeffAdd q F Z (monicWordSeq q F R (succ F)) := by
  intro R
  let B := lowPower q F N A D
  let M := monicWordSeq q F R (succ F)
  have pos := le_trans Common.one_le_two hq
  have red := low_reduced q F N A D hq (le_trans Common.one_le_two hF)
  have neg : Γ ⊢[PRAAx] coeffScale q F (pred q) M ≐ coeffAdd q F Z (coeffScale q F (pred q) B) :=
    (monic_word_relation_neg q F (substitutionVector q F N A D Z) hq hF).eqTrans
      (coeff_add_reduced_any q F Z _ pos)
  have sum := (add_comm_vec q F B _).eqTrans (coeff_add_of_sub q F _ B Z pos red hZ neg)
  refine (low_power_vector q F N A D hq hF hFN).eqSymm.eqTrans (Prf.eqSymm ?_)
  refine (sum_congr q F sum.eqSymm (.eqRefl M)).eqTrans ((add_assoc_vec q F _ _ _ pos).eqTrans ?_)
  have inv := (add_comm_vec q F _ M).eqTrans (coeff_add_inverse_any q F M pos)
  exact (sum_congr q F (.eqRefl B) inv).eqTrans (coeff_add_zero_of_red q F B pos red)

omit [ModularCoefficients] in
/-- A scalar multiple of the unit has no positive coordinates. -/
theorem scalar_unit_off_origin (q F p u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i F) (hi0 : Γ ⊢[PRAAx] lt zero i) :
    Γ ⊢[PRAAx] entry (coeffScale q F p (coeffScale q F u (coeffUnit q F zero zero))) i ≐ zero := by
  have pos := le_trans Common.one_le_two hq
  have red := unit_basis q F zero zero hq (le_trans hi0 (le_of_lt hi)) (pw_one_le pos F)
  refine (entry_congr ((scale_mul q F p u _ pos).eqTrans (scalar_right_congr q F _ red))
    (.eqRefl i)).eqTrans ?_
  rw [CoordinateCoefficients.coordinate_scale]
  have z := (basis_at q F zero i hq hi).eqTrans (eqb_zero_of_gt hi0)
  exact (scalar_vector_at q F (p*u) _ i hi).eqTrans
    ((congrAp2 remF ((congrMul (.eqRefl _) z).eqTrans (mul_zero _)) (.eqRefl q)).eqTrans (rem_zero q))

omit [ModularCoefficients] [MonicCoefficients] in
/-- At a coordinate where the offset vanishes, the two words have
the same digit modulo `q`. -/
theorem offset_zero_coordinate (q F P Z M i : PTm n)
    (low : Γ ⊢[PRAAx] coeffScale q F one P ≐ coeffAdd q F Z M)
    (hi : Γ ⊢[PRAAx] lt i F) (hz : Γ ⊢[PRAAx] entry Z i ≐ zero) :
    Γ ⊢[PRAAx] rem (entry P i) q ≐ rem (entry M i) q := by
  rw [CoordinateCoefficients.coordinate_scale, CoordinateCoefficients.coordinate_add] at low
  refine (project_at q F P i hi).eqSymm.eqTrans ((entry_congr low (.eqRefl i)).eqTrans ?_)
  exact (sum_vector_at q F Z M i hi).eqTrans
    (congrAp2 remF ((congrAdd hz (.eqRefl _)).eqTrans (zero_add _)) (.eqRefl q))

#print axioms monic_word_relation_neg
#print axioms monic_substitution_low
#print axioms scalar_unit_off_origin
#print axioms offset_zero_coordinate

end LeanProofs.IPRA.Algebra.FiniteSeries

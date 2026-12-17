import IPRADerivations.Algebra.DividedPowers.ReductionKernel
import IPRADerivations.Algebra.FiniteSeries.UnitLift
import IPRADerivations.Algebra.FiniteSeries.SumNormalization
import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits
import IPRADerivations.Algebra.FiniteSeries.TowerScalarUnit

/-! # An inverse modulo a divisor lifts to an inverse, at any precision

Let `(q, F, R, S)` be a monic packet, `Q` a divisor of `q`, and `k` a term
with `q ∣ Q^k`. If two vectors `a`, `b` satisfy `a·b = 1` in the packet
modulo `Q`, then `a` has an inverse in the packet modulo `q`
(`residue_unit_lift`). The exponent `k` is a term: no numeral bound on the
precision is used.

The proof is the classical one. The defect `m = 1 − a·b`, computed modulo `q`,
reduces to zero modulo `Q`, because the reduction is a coefficient
homomorphism (`full_hom`); so `m = Q·h` with the explicit cofactor of
`kernel_vector`; and `unit_lift_scaled` inverts `a` with the geometric sum of
`Q·h`, which stops because `q ∣ Q^k`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open Coefficients CoordinateCoefficients PackedMonicCoefficients

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  [PackedMonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- An inverse in the packet modulo a divisor `Q` of `q` gives an inverse in the packet modulo
`q`, when `q` divides a power `Q^k`; `k` may be any term. -/
theorem residue_unit_lift (q Q F R S T a b k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hQ : Γ ⊢[PRAAx] le two Q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) (dv : Γ ⊢[PRAAx] dvd Q q)
    (hk : Γ ⊢[PRAAx] dvd q (pw Q k))
    (inv : Γ ⊢[PRAAx] coeffMul Q F (residueRelation q Q F R) T a b ≐
      coeffUnit Q F (residueRelation q Q F R) T) :
    ∃ w : PTm n, Γ ⊢[PRAAx] coeffMul q F R S a w ≐ coeffUnit q F R S := by
  letI : UnitalCoefficients :=
    ⟨fun q F R S A hq hF hR => monic_unit_action q F R S A hq hF hR⟩
  have hq1 := le_trans Common.one_le_two hq
  have hQ1 := le_trans Common.one_le_two hQ
  have posQ := Common.pos_of_one_le hQ1
  have hRb : Γ ⊢[PRAAx] lt (residueRelation q Q F R) (pw Q F) := residue_relation_lt q Q F R hQ1
  have hom := full_hom q Q F R S T hq hQ dv hF hR
  have absorbR : ∀ A B : PTm n, Γ ⊢[PRAAx]
      coeffMul Q F (residueRelation q Q F R) T A (inst2 projectBody B (pairT Q F)) ≐
        coeffMul Q F (residueRelation q Q F R) T A B := fun A B =>
    (mul_pair_congr _ _ _ _ (.eqRefl _) (project_entry Q F B)).eqTrans
      ((coeff_scalar_right Q F _ T one A B hQ1 hF).eqTrans (one_product Q F _ T A B hQ1))
  have absorbL : ∀ A B : PTm n, Γ ⊢[PRAAx]
      coeffMul Q F (residueRelation q Q F R) T (inst2 projectBody A (pairT Q F)) B ≐
        coeffMul Q F (residueRelation q Q F R) T A B := fun A B =>
    (mul_pair_congr _ _ _ _ (project_entry Q F A) (.eqRefl _)).eqTrans
      ((coeff_scalar_left Q F _ T one A B hQ1).eqTrans (one_product Q F _ T A B hQ1))
  have eP : Γ ⊢[PRAAx] inst2 projectBody (coeffMul q F R S a b) (pairT Q F) ≐
      coeffUnit Q F (residueRelation q Q F R) T :=
    (coeff_map_mul projectBody q F R S Q F _ T (pairT Q F) a b hom).eqTrans
      ((absorbL _ _).eqTrans ((absorbR _ _).eqTrans inv))
  have em : Γ ⊢[PRAAx] inst2 projectBody
      (coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) (coeffMul q F R S a b)))
      (pairT Q F) ≐
      coeffAdd Q F (coeffUnit Q F (residueRelation q Q F R) T)
        (coeffScale Q F (pred q) (coeffUnit Q F (residueRelation q Q F R) T)) :=
    (coeff_map_add projectBody q F R S Q F _ T (pairT Q F) _ _ hom).eqTrans
      (sum_congr _ _ hom.andE₂.andE₁
        ((coeff_map_scale_of_hom projectBody q F R S Q F _ T (pairT Q F) (pred q) _
          hq hF hR hQ hF hRb hom).eqTrans (scalar_right_congr Q F (pred q) eP)))
  have predEq : Γ ⊢[PRAAx] rem (pred q) Q ≐ rem (pred Q) Q :=
    (pred_rem_of_dvd Q q hQ1 hq1 dv).eqTrans
      (Division.div_mod_of_lt posQ (Common.pred_lt posQ)).andE₂.eqSymm
  have sc := coeff_scale_residue Q F (pred q) (pred Q)
    (coeffUnit Q F (residueRelation q Q F R) T) hQ1 predEq
  have oneQ : Γ ⊢[PRAAx] one + pred Q ≐ Q :=
    (add_comm one (pred Q)).eqTrans ((succ_eq_add_one (pred Q)).eqSymm.eqTrans posQ.eqSymm)
  have sQ : Γ ⊢[PRAAx] coeffScale Q F (one + pred Q) (coeffUnit Q F (residueRelation q Q F R) T) ≐
      coeffScale Q F Q (coeffUnit Q F (residueRelation q Q F R) T) := by
    ipra_rw [oneQ] using [subst_coeffScale]
  have cancel : Γ ⊢[PRAAx] coeffAdd Q F (coeffUnit Q F (residueRelation q Q F R) T)
      (coeffScale Q F (pred Q) (coeffUnit Q F (residueRelation q Q F R) T)) ≐ coeffZero Q F :=
    (sum_congr _ _ (unit_reduced Q F _ T hQ hF hRb).eqSymm (.eqRefl _)).eqTrans
      ((scalar_add_vec Q F one (pred Q) _ hQ1).eqSymm.eqTrans
        (sQ.eqTrans (ModularCoefficients.coeff_scale_dvd Q F Q _ hQ1 (dvd_self' posQ))))
  have em0 := em.eqTrans ((sum_congr _ _ (.eqRefl _) sc).eqTrans cancel)
  have hz := (absorbR (coeffUnit Q F (residueRelation q Q F R) T)
    (coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) (coeffMul q F R S a b)))).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) em0)
  have red := coeff_add_reduced_any q F (coeffUnit q F R S)
    (coeffScale q F (pred q) (coeffMul q F R S a b)) hq1
  have mh := (kernel_vector q Q F _ T _ hq1 hQ hF hRb dv hz).eqTrans red
  have d0 := defect_of_difference q F R S a b _ hq1 (unit_reduced q F R S hq hF hR) red (.eqRefl _)
  have d1 := d0.eqTrans (sum_congr _ _ (.eqRefl _) (scalar_right_congr q F (pred q) mh.eqSymm))
  exact ⟨_, unit_lift_scaled q F R S a b Q _ k hq hF hR hk d1⟩

#print axioms residue_unit_lift

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

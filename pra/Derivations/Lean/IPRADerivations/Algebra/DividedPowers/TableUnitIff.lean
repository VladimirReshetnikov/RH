import IPRADerivations.Algebra.DividedPowers.TablePowerRule
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative
import IPRADerivations.Algebra.DividedPowers.OrdinaryUnitCriterion
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient

/-! # The units of the table ring and of the series ring

A divided-power table, or an ordinary truncated series, of positive length is
a unit of its ring exactly when its constant term has an inverse in the
coefficient packet:

* `TableRing.table_constant_inverse_of_unit`, `TableRing.table_isUnit_iff`;
* `OrdinaryRing.jet_constant_inverse_of_unit`, `OrdinaryRing.jet_isUnit_iff`.

The direction from the constant term is `table_unit_of_constant_inverse` and
`jet_unit_of_constant_inverse`. For the converse, the constant term of a
product is the product of the constant terms, so an inverse `B` of `A` gives
`1·(a₀·b₀) = 1`, and `1·b₀` is an inverse of `a₀`. Neither the length nor the
modulus needs a numeral bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

omit [ModularCoefficients] in
/-- From `1·(a·b) = 1` in a packet, `1·b` is an inverse of `a`. -/
theorem packet_inverse_of_reduced_product (q F R S a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (h : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (coeffMul q F R S a b) ≐
      coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S (coeffUnit q F R S) b) a ≐ coeffUnit q F R S :=
  (coeff_mul_assoc q F R S _ b a hq hF hR).eqTrans
    ((mul_pair_congr q F R S (.eqRefl _)
      (coeff_mul_comm q F R S b a (le_trans Common.one_le_two hq) hF)).eqTrans h)

/-- The constant term of an invertible table of positive length is invertible in the packet. -/
theorem table_constant_inverse_of_unit (A : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (h : IsUnit (ofTable c A)) :
    ∃ b : PTm n, Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S b (entry A zero) ≐
      coeffUnit c.q c.F c.R c.S := by
  obtain ⟨e, he⟩ := h.exists_right_inv
  induction e using table_ind c with
  | _ B =>
    have pos := table_modulus_pos c
    have eq : Γ ⊢[PRAAx] reduceTable c (tableMul c.q c.F c.R c.S c.N A B) ≐
        reduceTable c (jetUnit c.q c.F c.R c.S c.N) := (of_table_eq c).1 he
    have l : Γ ⊢[PRAAx] entry (reduceTable c (tableMul c.q c.F c.R c.S c.N A B)) zero ≐
        coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
          (coeffMul c.q c.F c.R c.S (entry A zero) (entry B zero)) :=
      (jet_act_at c.q c.F c.R c.S c.N _ _ zero hn).eqTrans
        (mul_pair_congr _ _ _ _ (.eqRefl _) (table_mul_at_zero _ _ _ _ _ _ _ pos hn))
    have r : Γ ⊢[PRAAx] entry (reduceTable c (jetUnit c.q c.F c.R c.S c.N)) zero ≐
        coeffUnit c.q c.F c.R c.S :=
      (jet_act_at c.q c.F c.R c.S c.N _ _ zero hn).eqTrans
        ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_unit_at_zero _ _ _ _ _ hn)).eqTrans
          (unit_square _ _ _ _ c.hq c.hF c.hR))
    exact ⟨_, packet_inverse_of_reduced_product c.q c.F c.R c.S _ _ c.hq c.hF c.hR
      (l.eqSymm.eqTrans ((entry_congr eq (.eqRefl zero)).eqTrans r))⟩

/-- A table of positive length is a unit exactly when its constant term is invertible. -/
theorem table_isUnit_iff (A : PTm n) (hn : Γ ⊢[PRAAx] le one c.N) :
    IsUnit (ofTable c A) ↔ ∃ b : PTm n,
      Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S b (entry A zero) ≐ coeffUnit c.q c.F c.R c.S :=
  ⟨table_constant_inverse_of_unit c A hn, fun ⟨b, h⟩ => table_unit_of_constant_inverse c A b h⟩

#print axioms packet_inverse_of_reduced_product
#print axioms table_constant_inverse_of_unit
#print axioms table_isUnit_iff

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The constant term of an invertible series of positive length is invertible in the packet. -/
theorem jet_constant_inverse_of_unit (A : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (h : IsUnit (ofJet c A)) :
    ∃ b : PTm n, Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S b (entry A zero) ≐
      coeffUnit c.q c.F c.R c.S := by
  obtain ⟨e, he⟩ := h.exists_right_inv
  induction e using jet_ind c with
  | _ B =>
    have pos := table_modulus_pos c
    have eq : Γ ⊢[PRAAx] reduceTable c (jetMul c.q c.F c.R c.S c.N A B) ≐
        reduceTable c (jetUnit c.q c.F c.R c.S c.N) := (of_jet_eq c).1 he
    have l : Γ ⊢[PRAAx] entry (reduceTable c (jetMul c.q c.F c.R c.S c.N A B)) zero ≐
        coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
          (coeffMul c.q c.F c.R c.S (entry A zero) (entry B zero)) :=
      (jet_act_at c.q c.F c.R c.S c.N _ _ zero hn).eqTrans
        (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_mul_at_zero _ _ _ _ _ _ _ pos hn))
    have r : Γ ⊢[PRAAx] entry (reduceTable c (jetUnit c.q c.F c.R c.S c.N)) zero ≐
        coeffUnit c.q c.F c.R c.S :=
      (jet_act_at c.q c.F c.R c.S c.N _ _ zero hn).eqTrans
        ((mul_pair_congr _ _ _ _ (.eqRefl _) (jet_unit_at_zero _ _ _ _ _ hn)).eqTrans
          (unit_square _ _ _ _ c.hq c.hF c.hR))
    exact ⟨_, TableRing.packet_inverse_of_reduced_product c.q c.F c.R c.S _ _ c.hq c.hF c.hR
      (l.eqSymm.eqTrans ((entry_congr eq (.eqRefl zero)).eqTrans r))⟩

/-- A series of positive length is a unit exactly when its constant term is invertible. -/
theorem jet_isUnit_iff (A : PTm n) (hn : Γ ⊢[PRAAx] le one c.N) :
    IsUnit (ofJet c A) ↔ ∃ b : PTm n,
      Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S b (entry A zero) ≐ coeffUnit c.q c.F c.R c.S :=
  ⟨jet_constant_inverse_of_unit c A hn, fun ⟨b, h⟩ => jet_unit_of_constant_inverse c A b hn h⟩

#print axioms jet_constant_inverse_of_unit
#print axioms jet_isUnit_iff

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

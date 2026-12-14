import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.DividedPowers.TableEvaluationLinear
import IPRADerivations.Algebra.DividedPowers.TableFinite

/-! # A common factor in an evaluated polynomial derivative

When P = 1 + ρ Q, differentiation removes the unit before
evaluation. For fixed degree bounds the coefficient test can
instead be made on positive rows in the table ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem poly_derivative_unit_add_act (q F R S N P ρ Q : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F)
    (eq : Γ ⊢[PRAAx] P ≐ jetAdd q F (succ N) (jetUnit q F R S (succ N))
      (jetAct q F R S (succ N) ρ Q)) :
    Γ ⊢[PRAAx] polyDerivative q F N P ≐ jetAct q F R S N ρ (polyDerivative q F N Q) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,eq] using [subst_polyDerivative,subst_jetAct,subst_jetUnit,subst_jetAdd]
  ipra_scope i sh Δ shifting [q,F,R,S,N,P,ρ,Q]
  have live := Common.succ_le_succ hi
  have nil := (sequence_decode constantBody (x := constantData q' F' (coeffUnit q' F' R' S'))
    live).eqTrans (constant_succ _ _ _ _)
  have row := (entry_congr eq (.eqRefl _)).eqTrans ((jet_add_at _ _ _ _ _ _ live).eqTrans
    ((sum_congr _ _ nil (jet_act_at _ _ _ _ _ _ _ _ live)).eqTrans (zero_add_product _ _ _ _ _ _ hq)))
  refine (poly_derivative_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine (scalar_right_congr _ _ _ row).eqTrans (Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _)
    (poly_derivative_at _ _ _ _ _ hi).eqSymm))
  exact (coeff_scalar_right _ _ _ _ _ _ _ hq hF).eqSymm

namespace TableRing

variable (c : TableContext Γ)

theorem table_derivative_factor (x d P ρ Q : PTm n)
    (eq : Γ ⊢[PRAAx] P ≐ jetAdd c.q c.F (succ (succ d)) (jetUnit c.q c.F c.R c.S (succ (succ d)))
      (jetAct c.q c.F c.R c.S (succ (succ d)) ρ Q)) :
    let D A := polyDerivative c.q c.F (succ d) A
    let E A := ofTable c (evalTable c.q c.F c.R c.S d (succ c.N) x A)
    E (D P) = constantTable c ρ * E (D Q) := by
  have diff := poly_derivative_unit_add_act _ _ _ _ _ _ _ _ (table_modulus_pos c) c.hF eq
  refine (of_table_congr c (eval_table_congr _ _ _ _ _ _ (.eqRefl _) diff)).trans ?_
  exact (of_table_congr c (eval_table_act _ _ _ _ _ _ _ _ _ c.hq c.hF c.hR)).trans
    (of_table_act_long c _ _ _ (le_succ_self _))

omit [Coefficients] in
private theorem factor_finite_value {R : Type*} [CommRing R] (r : ℕ → R) (x ρ : R) (d : ℕ)
    (h : ∀ j, j ≤ d → ∃ u, r j = ρ * u) :
    ∃ u, finiteValue r x d = ρ * u := by
  induction d with
  | zero => exact h 0 (Nat.le_refl _)
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    obtain ⟨b,hb⟩ := h (d+1) (Nat.le_refl _)
    refine ⟨a + b * x ^ (d+1), ?_⟩
    rw [finiteValue,ha,hb]
    ring

variable [ModularCoefficients]

theorem table_scalar_num (j : ℕ) : tableScalar c (num j) = j := by
  cases j with
  | zero =>
    unfold tableScalar
    rw [num,constant_table_congr c (ModularCoefficients.coeff_scale_dvd _ _ _ _
      (table_modulus_pos c) (rem_zero _)), constant_table_zero, Nat.cast_zero]
  | succ j =>
    unfold tableScalar constantTable
    rw [num,of_table_const_scale_num_succ,Nat.cast_succ]
    exact _root_.mul_one _

theorem table_derivative_factor_of_rows (x P ρ : PTm n) (d : ℕ)
    (h : ∀ j, j ≤ d → ∃ u, rowValue c P (j+1) = constantTable c ρ * u) :
    ∃ u, ofTable c (evalTable c.q c.F c.R c.S (num d) (succ c.N) x
      (polyDerivative c.q c.F (succ (num d)) P)) = constantTable c ρ * u := by
  rw [of_table_finite_derivative]
  refine factor_finite_value _ _ _ _ ?_
  intro j hj
  obtain ⟨u,hu⟩ := h j hj
  refine ⟨((j : Carrier c)+1)*u, ?_⟩
  rw [hu]
  ring

#print axioms poly_derivative_unit_add_act
#print axioms table_derivative_factor
#print axioms table_scalar_num
#print axioms table_derivative_factor_of_rows

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers

import IPRADerivations.Algebra.DividedPowers.OrdinaryConstants
import IPRADerivations.Algebra.DividedPowers.OrdinaryPower
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.DividedPowers.TableFinite
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative
import IPRADerivations.Algebra.FiniteSeries.JetEvaluation

/-! # Fixed degree polynomials as ordinary jets

Read the constant coefficient of a divided-power table into an
ordinary jet of arbitrary length. This allows a single set of row
identities to evaluate the polynomial in both rings. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem constant_empty : constant c (coeffZero c.q c.F) = 0 :=
  congrArg Jet.mk (constant_table_zero c)

omit [ModularCoefficients] in
theorem constant_sum (a b : PTm n) :
    constant c (coeffAdd c.q c.F a b) = constant c a + constant c b :=
  congrArg Jet.mk (constant_table_add c a b)

variable (M : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)

def initialJet : Carrier c →+* Jet (atLength c M) where
  toFun := Quotient.lift (fun A => constant (atLength c M) (entry A zero)) (by
    intro A B h
    have read (Z : PTm n) : constant (atLength c M) (entry (reduceTable c Z) zero) =
        constant (atLength c M) (entry Z zero) := by
      unfold reduceTable
      rw [constant_congr _ (jet_act_at _ _ _ _ _ _ _ _ hn)]
      exact (constant_product (atLength c M) _ _).trans (_root_.one_mul _)
    exact (read A).symm.trans ((constant_congr _
      (entry_congr (show Γ ⊢[PRAAx] reduceTable c A ≐ reduceTable c B from h) (.eqRefl zero))).trans (read B)))
  map_zero' := (constant_congr _ (jet_zero_at _ _ _ zero hn)).trans (constant_empty _)
  map_one' := constant_congr _ ((sequence_decode constantBody (i := zero) hn).eqTrans (constant_zero _ _ _))
  map_add' A B := by
    induction A using table_ind c
    induction B using table_ind c
    exact (constant_congr _ (jet_add_at _ _ _ _ _ _ hn)).trans (constant_sum _ _ _)
  map_mul' A B := by
    induction A using table_ind c
    induction B using table_ind c
    exact (constant_congr _ (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) hn)).trans
      (constant_product _ _ _)

theorem initialJet_constant (a : PTm n) :
    initialJet c M hn (constantTable c a) = constant (atLength c M) a :=
  constant_congr _ ((sequence_decode constantBody (i := zero) hn).eqTrans (constant_zero _ _ _))

theorem of_jet_power_num (x : PTm n) (d : ℕ) :
    ofJet c (jetPower c.q c.F c.R c.S c.N x (num d)) = ofJet c x ^ d := by
  rw [← jetPow_ofJet]
  induction d with
  | zero => rw [num, jetPow_zero, _root_.pow_zero]
  | succ d ih => rw [num, jetPow_succ, ih, _root_.pow_succ]

theorem of_jet_finite (x A : PTm n) (d : ℕ) :
    ofJet c (evalJet c.q c.F c.R c.S (num d) c.N x A) =
      finiteValue (fun j => constant c (entry A (num j))) (ofJet c x) d := by
  unfold evalJet
  induction d with
  | zero =>
    rw [of_jet_congr c (taylor_at_succ _ _ _ _ _ _ _ _ _), of_jet_add, of_jet_act,
      of_jet_power_num, _root_.pow_zero, _root_.mul_one, constant_congr c (jet_entry _ _),
      num, of_jet_congr c (taylor_at_zero _ _ _ _ _ _ _ _), of_jet_zero, _root_.zero_add]
    rfl
  | succ d ih =>
    rw [of_jet_congr c (taylor_at_succ _ _ _ _ _ _ _ _ _), of_jet_add, of_jet_act,
      of_jet_power_num, constant_congr c (jet_entry _ _), num, ih]
    rfl

theorem of_jet_finite_of_rows (x A : PTm n) (d : ℕ) (r : ℕ → Carrier c)
    (h : ∀ j, j ≤ d → rowValue c A j = r j) :
    ofJet (atLength c M) (evalJet c.q c.F c.R c.S (num d) M x A) =
      finiteValue (fun j => initialJet c M hn (r j)) (ofJet (atLength c M) x) d :=
  (of_jet_finite (atLength c M) x A d).trans (finiteValue_congr _ _ (by
    intro j hj
    rw [← h j hj]
    exact (initialJet_constant c M hn (entry A (num j))).symm))

#print axioms initialJet
#print axioms initialJet_constant
#print axioms of_jet_power_num
#print axioms of_jet_finite
#print axioms of_jet_finite_of_rows

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

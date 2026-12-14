import IPRADerivations.Algebra.DividedPowers.TableActionSlope
import IPRADerivations.Algebra.DividedPowers.OrdinaryQuadratic
import IPRADerivations.Algebra.DividedPowers.TableConstantSub

/-! # Reading a divided-power row into the ring of constant tables

The row operation respects the equality of reduced representatives,
even when a stored entry has a noncanonical code. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def constantTable (a : PTm n) : Carrier c := ofTable c (jetConst c.q c.F c.N a)

def tableScalar (m : PTm n) : Carrier c :=
  constantTable c (coeffScale c.q c.F m (coeffUnit c.q c.F c.R c.S))

omit [ModularCoefficients] in
theorem constant_table_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : constantTable c a = constantTable c b := by
  apply of_table_congr
  ipra_rw [h] using [subst_jetConst]

omit [ModularCoefficients] in
theorem constant_table_add (a b : PTm n) :
    constantTable c (coeffAdd c.q c.F a b) = constantTable c a + constantTable c b :=
  of_table_const_add c a b

theorem constant_table_mul (a b : PTm n) :
    constantTable c (coeffMul c.q c.F c.R c.S a b) = constantTable c a * constantTable c b :=
  of_table_const_mul c a b

theorem constant_table_zero : constantTable c (coeffZero c.q c.F) = 0 := by
  have eq := constant_table_congr c (empty_add_empty c.q c.F)
  rw [constant_table_add] at eq
  exact _root_.add_left_cancel (eq.trans (_root_.add_zero _).symm)

omit [ModularCoefficients] in
theorem constant_table_one : constantTable c (coeffUnit c.q c.F c.R c.S) = 1 := rfl

theorem constant_table_scale (m a : PTm n) :
    constantTable c (coeffScale c.q c.F m a) = tableScalar c m * constantTable c a := by
  let u := coeffUnit c.q c.F c.R c.S
  have eq := constant_table_congr c ((coeff_scalar_right c.q c.F c.R c.S m u a
    (table_modulus_pos c) c.hF).eqTrans
    (coeff_scalar_left _ _ _ _ _ _ _ (table_modulus_pos c)).eqSymm)
  unfold u at eq
  rw [constant_table_mul, constant_table_mul, constant_table_one, _root_.one_mul] at eq
  exact eq

theorem constant_table_two (a : PTm n) :
    constantTable c (coeffScale c.q c.F two a) = 2 * constantTable c a := by
  unfold constantTable
  rw [show two = succ (one : PTm n) from rfl, of_table_const_scale_succ,
    of_table_const_scale_one, _root_.two_mul]

def row (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) : Carrier c → Carrier c :=
  Quotient.lift (fun A => constantTable c (entry A i)) (by
    intro A B h
    have read (Z : PTm n) : constantTable c (entry (reduceTable c Z) i) =
        constantTable c (entry Z i) := by
      unfold reduceTable
      rw [constant_table_congr c (jet_act_at _ _ _ _ _ _ _ _ hi), constant_table_mul,
        constant_table_one, _root_.one_mul]
    exact (read A).symm.trans ((constant_table_congr c
      (entry_congr (show Γ ⊢[PRAAx] reduceTable c A ≐ reduceTable c B from h) (.eqRefl i))).trans (read B)))

theorem row_table (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) (A : PTm n) :
    row c i hi (ofTable c A) = constantTable c (entry A i) := rfl

theorem row_add (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) (X Y : Carrier c) :
    row c i hi (X + Y) = row c i hi X + row c i hi Y := by
  induction X using table_ind c with | _ A =>
  induction Y using table_ind c with | _ B =>
  rw [← of_table_add, row_table, constant_table_congr c (jet_add_at _ _ _ _ _ _ hi), constant_table_add]
  rfl

theorem row_neg (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) (X : Carrier c) :
    row c i hi (-X) = -row c i hi X := by
  induction X using table_ind c with | _ A =>
  rw [← of_table_neg, row_table, constant_table_congr c (jet_scale_at _ _ _ _ _ _ hi)]
  exact of_table_const_neg _ _

theorem row_sub (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) (X Y : Carrier c) :
    row c i hi (X - Y) = row c i hi X - row c i hi Y := by
  rw [sub_eq_add_neg, row_add, row_neg, sub_eq_add_neg]

theorem row_act (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) (a : PTm n) (X : Carrier c) :
    row c i hi (constantTable c a * X) = constantTable c a * row c i hi X := by
  induction X using table_ind c with | _ A =>
  unfold constantTable
  rw [← of_table_act, row_table, constant_table_congr c (jet_act_at _ _ _ _ _ _ _ _ hi), constant_table_mul]
  rfl

theorem row_scalar (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) (m : PTm n) (X : Carrier c) :
    row c i hi (tableScalar c m * X) = tableScalar c m * row c i hi X :=
  row_act c i hi _ X

#print axioms constantTable
#print axioms tableScalar
#print axioms constant_table_congr
#print axioms constant_table_add
#print axioms constant_table_mul
#print axioms constant_table_zero
#print axioms constant_table_one
#print axioms constant_table_scale
#print axioms constant_table_two
#print axioms row
#print axioms row_table
#print axioms row_add
#print axioms row_neg
#print axioms row_sub
#print axioms row_act
#print axioms row_scalar

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

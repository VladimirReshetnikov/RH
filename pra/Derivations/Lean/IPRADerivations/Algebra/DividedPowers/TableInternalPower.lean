import IPRADerivations.Algebra.DividedPowers.TablePower
import IPRADerivations.Algebra.DividedPowers.TableShift
import IPRADerivations.Algebra.DividedPowers.TableLength
import IPRADerivations.Algebra.DividedPowers.TablePowerConstant
import IPRADerivations.Foundations.SequencePrefixRules

/-! # Internal exponents on divided-power tables

The exponent is a term of the arithmetic theory, so natural powers in the table
ring only cover numerals. `tablePow c A j` is the power of a class of tables
with a term exponent, the counterpart of `OrdinaryRing.jetPow`:

* `table_power_of_eq`: the internal power has the same class on two
  representatives of a class (induction in iPRA on the exponent);
* `of_table_power_long`: the class of a power does not depend on the table
  length used to compute it;
* `tablePow`, with `tablePow_ofTable`, `tablePow_congr`, `tablePow_zero`,
  `tablePow_succ`, `tablePow_add`, `tablePow_one`, `tablePow_mul` (product of
  two classes) and `tablePow_pow` (iterated powers);
* for an exponent `k+1` divisible by the modulus: `tablePow_constant` (the
  power is the constant given by the constant term), `tablePow_nilpotent`,
  `tablePow_initial_unit` and `tablePow_inverse` (`A^k·A = 1` when the
  constant term of `A` is one). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequencePrefix (same_through_at same_through_refl)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- An entry of a power below the shorter of two lengths does not depend on the length. -/
theorem table_power_entry_long (q F R S N M Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (hM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] entry (tablePower q F R S M Z m) i ≐ entry (tablePower q F R S N Z m) i :=
  same_through_at (table_power_agree q F R S M N Z Z i m (lt_of_lt_of_le hi hM) hi
    (same_through_refl Z i)) (le_refl i)

variable [ModularCoefficients] (c : TableContext Γ)

omit [ModularCoefficients] in
/-- The class of a power does not depend on the table length used to compute it. -/
theorem of_table_power_long (M Z m : PTm n) (hM : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (tablePower c.q c.F c.R c.S M Z m) =
      ofTable c (tablePower c.q c.F c.R c.S c.N Z m) := by
  refine of_table_prefix c _ _ ?_
  ipra_enter [hi] with [hM] using [subst_tablePower,subst_entry]
  exact table_power_entry_long _ _ _ _ _ _ _ _ _ hi hM

private def powerClassRule (A B j : PTm n) : Prop :=
  ofTable c (tablePower c.q c.F c.R c.S c.N A j) =
    ofTable c (tablePower c.q c.F c.R c.S c.N B j)

omit [ModularCoefficients] in
private theorem power_class_base (A B : PTm n) : powerClassRule c A B zero :=
  (of_table_congr c (table_power_zero _ _ _ _ _ _)).trans
    (of_table_congr c (table_power_zero _ _ _ _ _ _)).symm

omit [ModularCoefficients] in
private theorem power_class_step (A B j : PTm n) (h : ofTable c A = ofTable c B)
    (ih : powerClassRule c A B j) : powerClassRule c A B (succ j) := by
  unfold powerClassRule at ih ⊢
  rw [of_table_congr c (table_power_succ _ _ _ _ _ A j),
    of_table_congr c (table_power_succ _ _ _ _ _ B j), of_table_mul, of_table_mul, ih, h]

private theorem shift_class_eq (φ ψ : Fm PTm (n+1)) {A B : PTm n}
    (h : ofTable c A = ofTable c B) :
    ofTable (shifted c φ ψ) (Syn.shift A) = ofTable (shifted c φ ψ) (Syn.shift B) := by
  have e := congrArg (shiftHom c φ ψ) h
  rw [shift_table, shift_table] at e
  exact e

/-- The internal power has the same class on two representatives of a class. -/
theorem table_power_of_eq (j : PTm n) {A B : PTm n} (h : ofTable c A = ofTable c B) :
    ofTable c (tablePower c.q c.F c.R c.S c.N A j) =
      ofTable c (tablePower c.q c.F c.R c.S c.N B j) := by
  rw [of_table_eq]
  unfold reduceTable
  ipra_induct_upto j using [subst_jetAct,subst_coeffUnit,subst_tablePower]
  · exact (of_table_eq c).1 (power_class_base c A B)
  · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_tablePower,Syn.shift]
    exact (of_table_eq (shifted c _ _)).1 (power_class_step _ (Syn.shift A) (Syn.shift B) (var 0)
      (shift_class_eq c _ _ h) ((of_table_eq _).2 ih))

/-- The power of a class of tables with a term exponent. -/
def tablePow (A : Carrier c) (j : PTm n) : Carrier c :=
  Quotient.lift (s := tableSetoid c)
    (fun T => ofTable c (tablePower c.q c.F c.R c.S c.N T j))
    (fun _ _ h => table_power_of_eq c j ((of_table_eq c).2 h)) A

theorem tablePow_ofTable (T j : PTm n) :
    tablePow c (ofTable c T) j = ofTable c (tablePower c.q c.F c.R c.S c.N T j) := rfl

theorem tablePow_congr (A : Carrier c) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    tablePow c A i = tablePow c A j := by
  induction A using table_ind c
  exact of_table_congr c (table_power_congr _ _ _ _ _ (.eqRefl _) h)

theorem tablePow_zero (A : Carrier c) : tablePow c A zero = 1 := by
  induction A using table_ind c
  exact of_table_congr c (table_power_zero _ _ _ _ _ _)

theorem tablePow_succ (A : Carrier c) (j : PTm n) :
    tablePow c A (succ j) = tablePow c A j * A := by
  induction A using table_ind c
  exact of_table_congr c (table_power_succ _ _ _ _ _ _ _)

theorem tablePow_add (A : Carrier c) (i j : PTm n) :
    tablePow c A (i + j) = tablePow c A i * tablePow c A j := by
  induction A using table_ind c
  exact of_table_congr c (table_power_add _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem tablePow_one (A : Carrier c) : tablePow c A one = A := by
  rw [show (one : PTm n) = succ zero from rfl, tablePow_succ, tablePow_zero, _root_.one_mul]

private def powerMulRule (X Y j : PTm n) : Prop :=
  ofTable c (tablePower c.q c.F c.R c.S c.N (tableMul c.q c.F c.R c.S c.N X Y) j) =
    ofTable c (tablePower c.q c.F c.R c.S c.N X j) * ofTable c (tablePower c.q c.F c.R c.S c.N Y j)

private theorem power_mul_base (X Y : PTm n) : powerMulRule c X Y zero := by
  unfold powerMulRule
  rw [of_table_congr c (table_power_zero _ _ _ _ _ (tableMul c.q c.F c.R c.S c.N X Y)),
    of_table_congr c (table_power_zero _ _ _ _ _ X), of_table_congr c (table_power_zero _ _ _ _ _ Y),
    of_table_one, _root_.one_mul]

private theorem power_mul_step (X Y j : PTm n) (ih : powerMulRule c X Y j) :
    powerMulRule c X Y (succ j) := by
  unfold powerMulRule at ih ⊢
  have e1 : ofTable c (tablePower c.q c.F c.R c.S c.N (tableMul c.q c.F c.R c.S c.N X Y) (succ j)) =
      ofTable c (tablePower c.q c.F c.R c.S c.N (tableMul c.q c.F c.R c.S c.N X Y) j) *
        (ofTable c X * ofTable c Y) := of_table_congr c (table_power_succ _ _ _ _ _ _ _)
  have e2 : ofTable c (tablePower c.q c.F c.R c.S c.N X (succ j)) =
      ofTable c (tablePower c.q c.F c.R c.S c.N X j) * ofTable c X :=
    of_table_congr c (table_power_succ _ _ _ _ _ _ _)
  have e3 : ofTable c (tablePower c.q c.F c.R c.S c.N Y (succ j)) =
      ofTable c (tablePower c.q c.F c.R c.S c.N Y j) * ofTable c Y :=
    of_table_congr c (table_power_succ _ _ _ _ _ _ _)
  rw [e1, ih, e2, e3]
  ring

/-- The power of a product of two classes is the product of the powers. -/
theorem tablePow_mul (A B : Carrier c) (j : PTm n) :
    tablePow c (A * B) j = tablePow c A j * tablePow c B j := by
  induction A using table_ind c with
  | _ X =>
    induction B using table_ind c with
    | _ Y =>
      show ofTable c (tablePower c.q c.F c.R c.S c.N (tableMul c.q c.F c.R c.S c.N X Y) j) =
        ofTable c (tablePower c.q c.F c.R c.S c.N X j) *
          ofTable c (tablePower c.q c.F c.R c.S c.N Y j)
      rw [← of_table_mul, of_table_eq]
      unfold reduceTable
      ipra_induct_upto j using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_tableMul]
      · exact (of_table_eq c).1 (power_mul_base c X Y)
      · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_tablePower,subst_tableMul,
          Syn.shift]
        exact (of_table_eq (shifted c _ _)).1 (power_mul_step _ (Syn.shift X) (Syn.shift Y) (var 0)
          ((of_table_eq _).2 ih))

private def powerPowRule (X i j : PTm n) : Prop :=
  ofTable c (tablePower c.q c.F c.R c.S c.N (tablePower c.q c.F c.R c.S c.N X i) j) =
    ofTable c (tablePower c.q c.F c.R c.S c.N X (i * j))

omit [ModularCoefficients] in
private theorem power_pow_base (X i : PTm n) : powerPowRule c X i zero := by
  unfold powerPowRule
  rw [of_table_congr c (table_power_zero _ _ _ _ _ (tablePower c.q c.F c.R c.S c.N X i)),
    of_table_congr c (table_power_congr c.q c.F c.R c.S c.N (.eqRefl X) (mul_zero i)),
    of_table_congr c (table_power_zero _ _ _ _ _ X)]

omit [ModularCoefficients] in
private theorem power_pow_step (X i j : PTm n) (ih : powerPowRule c X i j) :
    powerPowRule c X i (succ j) := by
  unfold powerPowRule at ih ⊢
  have e1 : ofTable c (tablePower c.q c.F c.R c.S c.N (tablePower c.q c.F c.R c.S c.N X i) (succ j)) =
      ofTable c (tablePower c.q c.F c.R c.S c.N (tablePower c.q c.F c.R c.S c.N X i) j) *
        ofTable c (tablePower c.q c.F c.R c.S c.N X i) :=
    of_table_congr c (table_power_succ _ _ _ _ _ _ _)
  have e2 : ofTable c (tablePower c.q c.F c.R c.S c.N X (i * succ j)) =
      ofTable c (tablePower c.q c.F c.R c.S c.N X (i * j)) *
        ofTable c (tablePower c.q c.F c.R c.S c.N X i) :=
    (of_table_congr c (table_power_congr c.q c.F c.R c.S c.N (.eqRefl X) (mul_succ i j))).trans
      (of_table_congr c (table_power_add _ _ _ _ _ _ _ _ c.hq c.hF c.hR))
  rw [e1, ih, e2]

/-- An iterated power is the power with the product of the exponents. -/
theorem tablePow_pow (A : Carrier c) (i j : PTm n) :
    tablePow c (tablePow c A i) j = tablePow c A (i * j) := by
  induction A using table_ind c with
  | _ X =>
    show ofTable c (tablePower c.q c.F c.R c.S c.N (tablePower c.q c.F c.R c.S c.N X i) j) =
      ofTable c (tablePower c.q c.F c.R c.S c.N X (i * j))
    rw [of_table_eq]
    unfold reduceTable
    ipra_induct_upto j using [subst_jetAct,subst_coeffUnit,subst_tablePower]
    · exact (of_table_eq c).1 (power_pow_base c X i)
    · ipra_step [ih,_hi] using [subst_jetAct,subst_coeffUnit,subst_tablePower,Syn.shift]
      exact (of_table_eq (shifted c _ _)).1 (power_pow_step _ (Syn.shift X) (Syn.shift i) (var 0)
        ((of_table_eq _).2 ih))

/-- For an exponent divisible by the modulus, the power of a class is the constant given by the
constant term of a representative. -/
theorem tablePow_constant (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k)) :
    tablePow c (ofTable c f) (succ k) =
      constantTable c (coeffPower c.q c.F c.R c.S (entry f zero) (succ k)) :=
  (of_table_power_long c (succ c.N) f (succ k) (le_succ_self _)).symm.trans
    (table_power_constant c f k hk)

/-- A class with zero constant term is nilpotent, with an exponent divisible by the modulus. -/
theorem tablePow_nilpotent (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k))
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffZero c.q c.F) :
    tablePow c (ofTable c f) (succ k) = 0 :=
  (of_table_power_long c (succ c.N) f (succ k) (le_succ_self _)).symm.trans
    (table_power_nilpotent c f k hk hf)

/-- A class with constant term one has power one, for an exponent divisible by the modulus. -/
theorem tablePow_initial_unit (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k))
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) :
    tablePow c (ofTable c f) (succ k) = 1 :=
  (tablePow_constant c f k hk).trans
    (constant_table_congr c ((coeff_power_congr _ _ _ _ hf (.eqRefl _)).eqTrans
      (coeff_unit_power _ _ _ _ _ c.hq c.hF c.hR)))

/-- For a class with constant term one, the `k`-th power is the inverse when the modulus divides
`k+1`. -/
theorem tablePow_inverse (f k : PTm n) (hk : Γ ⊢[PRAAx] dvd c.q (succ k))
    (hf : Γ ⊢[PRAAx] entry f zero ≐ coeffUnit c.q c.F c.R c.S) :
    tablePow c (ofTable c f) k * ofTable c f = 1 :=
  (tablePow_succ c (ofTable c f) k).symm.trans (tablePow_initial_unit c f k hk hf)

#print axioms table_power_entry_long
#print axioms of_table_power_long
#print axioms table_power_of_eq
#print axioms tablePow
#print axioms tablePow_congr
#print axioms tablePow_zero
#print axioms tablePow_succ
#print axioms tablePow_add
#print axioms tablePow_one
#print axioms tablePow_mul
#print axioms tablePow_pow
#print axioms tablePow_constant
#print axioms tablePow_nilpotent
#print axioms tablePow_initial_unit
#print axioms tablePow_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

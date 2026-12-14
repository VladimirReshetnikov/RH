import IPRADerivations.Algebra.DividedPowers.TableAffineRows
import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Combinatorics.BinomialNumeral

/-! # Reading a finite divided-power convolution

At a fixed numeral index the encoded convolution is the ordinary
Leibniz sum in the ring of constant tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Combinatorics.Binomial (binom_numeral monus_numeral)
open LeanProofs.IPRA.PTm (num)
open Coefficients

def leibnizRow {R : Type*} [CommRing R] (x y : ℕ → R) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), (m.choose j : R) * (x j * y (m-j))

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def readerValue (f : PTm 2) (A : PTm n) (i : ℕ) := constantTable c (inst2 f (num i) A)

theorem constant_table_sum_num (f : PTm 2) (A : PTm n) (m : ℕ) :
    constantTable c (coeffSum f c.q c.F (num m) A) =
      ∑ j ∈ Finset.range m, readerValue c f A j := by
  induction m with
  | zero =>
    change constantTable c (coeffSum f c.q c.F zero A) = _
    rw [constant_table_congr c (coeff_sum_zero _ _ _ _),constant_table_zero,Finset.range_zero,
      Finset.sum_empty]
  | succ j ih =>
    change constantTable c (coeffSum f c.q c.F (succ (num j)) A) = _
    rw [constant_table_congr c (coeff_sum_succ _ _ _ _ _),constant_table_add,ih,Finset.sum_range_succ]
    rfl

theorem constant_table_binomial (f g : PTm 2) (A B : PTm n) (m : ℕ) :
    constantTable c (binomialConvolution f g c.q c.F c.R c.S A B (num m)) =
      leibnizRow (readerValue c f A) (readerValue c g B) m := by
  change constantTable c (coeffSum (binomialCross f g) c.q c.F (num (m+1))
    (crossData c.q c.F c.R c.S A B (num m))) = _
  rw [constant_table_sum_num]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have diff := congrInst2 g (monus_numeral (Γ := Γ) m j h) (.eqRefl B)
  have step := binomial_cross_at (Γ := Γ) f g c.q c.F c.R c.S A B (num m) (num j)
  have cell : Γ ⊢[PRAAx] inst2 (binomialCross f g) (num j) (crossData c.q c.F c.R c.S A B (num m)) ≐
      coeffScale c.q c.F (num (m.choose j))
        (coeffMul c.q c.F c.R c.S (inst2 f (num j) A) (inst2 g (num (m-j)) B)) := by
    refine step.eqTrans ?_
    ipra_rw [binom_numeral m j h,diff] using [subst_coeffScale,subst_coeffMul,subst_inst2]
  unfold readerValue
  rw [constant_table_congr c cell,constant_table_scale_num,constant_table_mul]

#print axioms constant_table_sum_num
#print axioms constant_table_binomial

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

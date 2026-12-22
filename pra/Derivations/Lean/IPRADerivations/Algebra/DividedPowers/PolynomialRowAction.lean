import IPRADerivations.Algebra.DividedPowers.PolynomialRows
import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.FiniteSeries.UnitTail
import IPRADerivations.Foundations.NumeralPrimes
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Polynomial rows for a unit plus a scalar multiple

The output is the actual sum code. When the input starts with the
zero code, the output starts with the unit code even before passing
to the quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_lt)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} {c : TableContext Γ}

theorem unit_add_act_initial (c : TableContext Γ) (ρ Q N : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hq : Γ ⊢[PRAAx] entry Q zero ≐ coeffZero c.q c.F) :
    Γ ⊢[PRAAx] entry (jetAdd c.q c.F N (jetUnit c.q c.F c.R c.S N)
      (jetAct c.q c.F c.R c.S N ρ Q)) zero ≐ coeffUnit c.q c.F c.R c.S := by
  have act := (jet_act_at c.q c.F c.R c.S N ρ Q zero hn).eqTrans
    ((mul_pair_congr _ _ _ _ (.eqRefl _) hq).eqTrans (empty_product _ _ _ _ _))
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  refine (jet_add_at _ _ _ _ _ _ hn).eqTrans ?_
  refine (sum_congr _ _ ((jet_unit_at_zero _ _ _ _ _ hn).eqTrans sq.eqSymm) act).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans ((zero_add_product _ _ _ _ _ _ (table_modulus_pos c)).eqTrans sq)

variable [ModularCoefficients]

theorem PolynomialRows.unit_add_act {Q : PTm n} {d : ℕ} {P : Polynomial (Carrier c)}
    (h : PolynomialRows c Q d P) (ρ : PTm n) :
    let N := num (d+1)
    PolynomialRows c (jetAdd c.q c.F N (jetUnit c.q c.F c.R c.S N)
      (jetAct c.q c.F c.R c.S N ρ Q)) d (1 + Polynomial.C (constantTable c ρ) * P) := by
  intro N
  refine ⟨Polynomial.natDegree_add_le _ _ |>.trans (max_le (by simp)
    (Polynomial.natDegree_C_mul_le _ _ |>.trans h.degree)), ?_⟩
  intro j hj
  have live : Γ ⊢[PRAAx] lt (num j) N := num_lt (Nat.succ_le_succ hj)
  have unit : constantTable c (entry (jetUnit c.q c.F c.R c.S N) (num j)) =
      (1 : Polynomial (Carrier c)).coeff j := by
    cases j with
    | zero =>
      rw [AddMonoidAlgebra.coeff_one_zero]
      exact (constant_table_congr c (jet_unit_at_zero _ _ _ _ _ live)).trans (constant_table_one c)
    | succ j =>
      rw [Polynomial.coeff_one, if_neg (Nat.succ_ne_zero j)]
      exact (constant_table_congr c ((sequence_decode constantBody live).eqTrans
        (constant_succ _ _ _ _))).trans (constant_table_zero c)
  refine (constant_table_congr c (jet_add_at _ _ _ _ _ _ live)).trans ?_
  rw [constant_table_add, unit, constant_table_congr c (jet_act_at _ _ _ _ _ _ _ _ live),
    constant_table_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  exact congrArg (fun x => _ + constantTable c ρ * x) (h.row j hj)

#print axioms unit_add_act_initial
#print axioms PolynomialRows.unit_add_act

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

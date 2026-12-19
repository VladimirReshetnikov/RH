import IPRADerivations.Algebra.DividedPowers.TableCoefficient
import IPRADerivations.Algebra.FiniteSeries.BinomialPrimeRow
import IPRADerivations.Algebra.DividedPowers.TableLogDerivative

/-! # The first prime row in the divided-power ring

The mixed part is a multiple of the scalar p over any coefficient
system. No division in the ring or restriction on its characteristic
is needed. -/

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

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

theorem row_zero_mul (h : Γ ⊢[PRAAx] le one c.N) (X Y : Carrier c) :
    row c zero h (X * Y) = row c zero h X * row c zero h Y := by
  induction X using table_ind c
  induction Y using table_ind c
  rw [← of_table_mul, row_table c zero h,
    constant_table_congr c (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) h),
    constant_table_mul]
  rfl

theorem row_constant (h : Γ ⊢[PRAAx] le one c.N) (a : PTm n) :
    row c zero h (constantTable c a) = constantTable c a :=
  constant_table_congr c ((sequence_decode constantBody (i := zero) h).eqTrans (constant_zero _ _ _))

theorem row_zero (i : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) :
    row c i hi 0 = 0 := by
  have h := row_add c i hi 0 0
  rw [_root_.zero_add] at h
  exact _root_.add_left_cancel (h.symm.trans (_root_.add_zero _).symm)

theorem row_one (h : Γ ⊢[PRAAx] le one c.N) :
    row c zero h 1 = 1 := row_constant c h (coeffUnit c.q c.F c.R c.S)

theorem row_prime_mul (p : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one c.N) (hi : Γ ⊢[PRAAx] lt p c.N)
    (X Y : Carrier c) (hx : row c zero hn X = 0) :
    ∃ Z : Carrier c, row c p hi (X * Y) =
      tableScalar c p * Z + row c p hi X * row c zero hn Y := by
  induction X using table_ind c
  induction Y using table_ind c
  rename_i A B
  rw [← of_table_reduced c A] at hx ⊢
  have start : Γ ⊢[PRAAx] entry (reduceTable c A) zero ≐ coeffZero c.q c.F := by
    refine of_table_const_exact c hn ?_ (empty_product _ _ _ _ _) (hx.trans (constant_table_zero c).symm)
    refine (jet_act_at _ _ _ _ _ _ _ _ hn).eqSymm.eqTrans ?_
    exact entry_congr (reduce_table_twice c A) (.eqRefl _)
  let Z := binomialPrimeQuotient jetEntry jetEntry c.q c.F c.R c.S (reduceTable c A) B p
  refine ⟨constantTable c Z, ?_⟩
  have split := binomial_prime_row jetEntry jetEntry c.q c.F c.R c.S (reduceTable c A) B p
    (table_modulus_pos c) hp ((jet_entry _ _).eqTrans start)
  rw [← of_table_mul, row_table, constant_table_congr c ((table_mul_at _ _ _ _ _ _ _ _ hi).eqTrans split),
    constant_table_add, constant_table_scale, constant_table_mul,
    constant_table_congr c (jet_entry _ _), constant_table_congr c (jet_entry _ _)]
  rfl

#print axioms row_zero_mul
#print axioms row_constant
#print axioms row_zero
#print axioms row_one
#print axioms row_prime_mul

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

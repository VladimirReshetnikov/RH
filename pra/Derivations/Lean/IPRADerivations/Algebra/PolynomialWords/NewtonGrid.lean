import IPRADerivations.Algebra.PolynomialWords.NewtonInversion
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ResidueCancellation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat
import IPRADerivations.Combinatorics.FallingFactorial
import IPRADerivations.Combinatorics.KummerDigits

/-!
# Recovering coefficients from a single adaptive sample

Expand each polynomial in the falling factorials. Compare the transformed
coefficients, multiplying the i-th by i!. At the first mismatch i, evaluation
at i detects that mismatch. Earlier falling factorials at i are multiples
of the corresponding factorials, and later ones vanish. For a prime p,
recovering N coefficients modulo p^k costs at most the valuation of (N−1)!
in additional digits.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.PolynomialWords.NewtonGrid

open_ipra
open PowerGrid (value isolate)
open LeanProofs.IPRA.Combinatorics.StirlingPowers (ff_zero_above)
open LeanProofs.IPRA.Combinatorics.FallingFactorial (ff_binom ff_self)
open LeanProofs.IPRA.Combinatorics.KummerDigits (val_fact_le)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory
open Valuation (val subst_val)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaled (f : PTm 2) (N x i : PTm n) :=
  inst2 (transform f) i (pairT N x) * fact i
ipra_subst scaled [subst_inst2, fact]

private def test (f g : PTm 2) : PTm 2 :=
  let z := var (n := 2) 1
  let M := fstT (fstT z)
  let N := sndT (fstT z)
  eqb (rem (scaled f N (fstT (sndT z)) (var 0)) M)
    (rem (scaled g N (sndT (sndT z)) (var 0)) M)

/-- First mismatch, with N as the default if all N comparisons succeed. -/
def sample (f g : PTm 2) (M N x y : PTm n) :=
  Search.mu (test f g) N (pairT (pairT M N) (pairT x y))
ipra_subst sample [Search.mu]

private theorem test_at (f g : PTm 2) (M N x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (test f g) i (pairT (pairT M N) (pairT x y)) ≐
      eqb (rem (scaled f N x i) M) (rem (scaled g N y i) M) := by
  ipra_eval [test, subst_scaled, subst_eqb]

private theorem earlier (f g : PTm 2) (M N x y i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (sample f g M N x y)) :
    Γ ⊢[PRAAx] rem (scaled f N x i) M ≐ rem (scaled g N y i) M := by
  have ne := Search.search_minimal (f := test f g) hi
  exact Common.eq_of_eqb_ne (.impI (ne.wk.impE ((test_at _ _ _ _ _ _ _).eqTrans Prf.hyp0)))

private theorem read_sample (f g : PTm 2) (M N x y i : PTm n)
    (hm : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hi : Γ ⊢[PRAAx] lt i N)
    (atSample : Γ ⊢[PRAAx] i ≐ sample f g M N x y)
    (eq : Γ ⊢[PRAAx] rem (value f N x i) M ≐ rem (value g N y i) M) :
    Γ ⊢[PRAAx] rem (scaled f N x i) M ≐ rem (scaled g N y i) M := by
  ipra_rw [change_basis, change_basis] at eq
  have same := isolate (row f) (row g) _ _ N i M hm hi (by
    ipra_enter [hj] with [atSample] using [subst_sample]
    ipra_scope j _ _ shifting [M,N,x,y,i]
    have e := earlier f g M' N' x' y' j (lt_congr (.eqRefl _) atSample hj)
    ipra_rw [row_at, row_at, ff_binom (le_of_lt hj)]
    refine (rem_of_eq (mul_assoc _ _ _).eqSymm).eqTrans ?_
    exact (Division.rem_mul_congr_all e (.eqRefl _)).eqTrans (rem_of_eq (mul_assoc _ _ _))) (by
    ipra_enter [hj, _hN]
    ipra_rw [row_at, row_at, ff_zero_above hj, mul_zero, mul_zero]) eq
  ipra_rw [row_at, row_at, ff_self] at same
  exact same

/-- The value at one integer recovers all the factorial-scaled coefficients. -/
theorem scaled_agreement (f g : PTm 2) (M N x y j : PTm n)
    (hm : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hj : Γ ⊢[PRAAx] lt j N)
    (eq : Γ ⊢[PRAAx]
      rem (value f N x (sample f g M N x y)) M ≐ rem (value g N y (sample f g M N x y)) M) :
    Γ ⊢[PRAAx] rem (scaled f N x j) M ≐ rem (scaled g N y j) M := by
  let i := sample f g M N x y
  ipra_cases (lt_or_le i N) as [hi,done] with [hm,hj,eq]
  · have hit := (Search.search_spec (f := test f g) (Γ := lt i N :: Γ)
      N zero (pairT (pairT M N) (pairT x y))).andE₂.andE₁.impE hi
    have no := Common.ne_of_eqb_zero ((test_at f g M N x y i).eqSymm.eqTrans hit)
    exact .botE _ (no.impE (read_sample f g M N x y i hm hi (.eqRefl _) eq))
  · exact earlier f g M N x y j (lt_of_lt_of_le hj done)

/-- The excess precision for N terms is the exponent of p in (N−1)!. -/
def precision (p k N : PTm n) := k + val p (fact (pred N))
ipra_subst precision [subst_val, fact]

def node (f g : PTm 2) (p k N x y : PTm n) :=
  sample f g (pw p (precision p k N)) N x y
ipra_subst node [subst_sample, subst_precision]

theorem separate (f g : PTm 2) (p k N x y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j N)
    (eq : Γ ⊢[PRAAx]
      rem (value f N x (node f g p k N x y)) (pw p (precision p k N)) ≐
      rem (value g N y (node f g p k N x y)) (pw p (precision p k N))) :
    Γ ⊢[PRAAx] rem (inst2 f j x) (pw p k) ≐ rem (inst2 g j y) (pw p k) := by
  refine invert f g _ N x y j (Common.pos_pw (Common.pos_of_two_le hp.andE₁) k) hj ?_
  ipra_enter [hi] with [hp,eq] using
    [Fermat.subst_prime, subst_node, subst_precision, PowerGrid.subst_value, pw]
  ipra_scope i _ _ shifting [p,k,N,x,y]
  apply ValuationMul.cancel_factorial hp hi
  exact scaled_agreement f g _ N' x' y' i (Common.pos_pw (Common.pos_of_two_le hp.andE₁) _) hi eq

theorem precision_le (p k N : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (precision p k N) (k + pred N) :=
  add_le_add_left k (val_fact_le p (pred N) hp)

theorem precision_lower (p k J : PTm n) :
    Γ ⊢[PRAAx] le k (precision p k J) :=
  le_add_right _ _

/-- To recover H+1 digits after losing at most D to denominators, work
modulo p^(workingLift H D J + 1). The same modulus separately covers
the denominator cost plus the valuation of any factorial through `J!`. -/
def workingLift (H D J : PTm n) := H + (D + pred J)
ipra_subst workingLift

theorem precision_workingLift (p H D J : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (precision p (succ H + D) J) (succ (workingLift H D J)) :=
  le_congr (.eqRefl _) ((add_assoc _ _ _).eqTrans (succ_add H _))
    (precision_le p (succ H + D) J hp)

theorem workingLift_digits (H D J : PTm n) :
    Γ ⊢[PRAAx] le (succ H + D) (succ (workingLift H D J)) :=
  le_congr (succ_add H D).eqSymm (.eqRefl _)
    (Order.succ_le_succ (add_le_add_left H (le_add_right D (pred J))))

theorem factorial_room (p d D H J : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le d J) :
    Γ ⊢[PRAAx] le (D + val p (fact d)) (succ (workingLift H D J)) := by
  have bound := le_trans (val_fact_le p d hp) (le_trans hd (Common.le_succ_pred J))
  exact le_trans (le_congr (.eqRefl _) (add_succ _ _) (add_le_add_left D bound))
    (Order.succ_le_succ (le_add_left _ H))

/-- A width of d + W pays for a second comparison with W coefficients
at target precision d. The denominator allowance is still available. -/
theorem output_precision (p H D d W J : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (d + W) J) :
    Γ ⊢[PRAAx] le (D + precision p d W) (succ (workingLift H D J)) := by
  have bound := le_trans (precision_le p d W hp)
    (le_trans (add_le_add_left d (Common.predecessor_le W)) (le_trans h (Common.le_succ_pred J)))
  exact le_trans (le_congr (.eqRefl _) (add_succ _ _) (add_le_add_left D bound))
    (Order.succ_le_succ (le_add_left _ H))

/-- If positive word length implies at least one slot, a grid wider
than `(d+1)^U d N` already accommodates all radix-`d+1` words of length `U`.
For radix one or length zero only the constant word remains. -/
theorem word_count_room (d U N J : PTm n)
    (room : Γ ⊢[PRAAx] lt (pw (succ d) U * d * N) J)
    (slots : Γ ⊢[PRAAx] (le one U ⟶ le one N)) :
    Γ ⊢[PRAAx] le (pw (succ d) U) J := by
  have hJ := le_trans (Common.one_le_succ _) room
  ipra_cases (zero_or_succ d) as [zd,hd] with [hJ,room,slots]
  · exact le_congr ((congrAp2 powF (.eqRefl U) (congrSucc zd)).eqTrans (pw_base_one _)).eqSymm
      (.eqRefl _) hJ
  ipra_cases (zero_or_succ U) as [zu,hu] with [hd,hJ,room,slots]
  · exact le_congr ((congrAp2 powF zu (.eqRefl (succ d))).eqTrans (pw_zero _)).eqSymm (.eqRefl _) hJ
  have factor := Common.one_le_mul _ _ (Common.one_le_of_pos hd) (slots.impE (Common.one_le_of_pos hu))
  ipra_le sl (le_of_lt room) + 𝔞 (pw (succ d) U) * sl factor

#print axioms precision_lower
#print axioms precision_workingLift
#print axioms workingLift_digits
#print axioms factorial_room

#print axioms output_precision
#print axioms word_count_room
#print axioms scaled_agreement
#print axioms separate
#print axioms precision_le

end LeanProofs.IPRA.Algebra.PolynomialWords.NewtonGrid

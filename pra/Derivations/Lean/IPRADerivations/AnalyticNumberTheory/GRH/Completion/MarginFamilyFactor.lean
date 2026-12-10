import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyLog

/-!
# A margin of the product gives a margin of every factor

For the family `S_o = block inner outer x o`, `o < N`, of `MarginFamilyTable`, with the common cap
`|S_o(c + w)| ≤ M` on a disk about a canonical point `c` (`MarginFamilyCap.capBlocks`), `1 ≤ M`,
suppose the product table `P_N = familyProduct inner outer x N` has the margin

    `|P_N(c)| ≥ a/D`.

Each factor is at most `M` at `c`, so dividing the product by the other `N − 1` factors gives:

* `family_tail_lower`: `|P_{N−j}(c)| ≥ a/(D·M^j)` for `j ≤ N` (induction on `j`, removing the
  last factor each time: `MarginStepProduct.factor_lower`);
* `family_partial_lower`: `|P_k(c)| ≥ a/(D·M^(N−k))` for `k ≤ N`;
* `family_factor_lower`: for every `o < N`

      `|S_o(c)| ≥ a/(D·M^(N−1))`

  (the exponent is `pred N`);
* `family_floor_blocks`: the same for all `o < N` at once, as `MarginFamilyLog.floorBlocks`;
* `family_log_of_margin`: if `1 ≤ a`, the logarithmic derivative of `P_N` at `c` is the sum of the
  logarithmic derivatives of the factors (`MarginFamilyLog.family_log` with these floors).

The constants `a`, `D`, `M`, `N` are arbitrary terms; nothing depends on the lengths of the
tables.

Not proved here (explicit hypotheses): `nonemptyBlocks`, the caps `capBlocks`, `canonical c`,
`1 ≤ S` (the radius denominator), `1 ≤ M`, `1 ≤ D`, the margin of the product, and `1 ≤ a` for the
logarithmic derivative. No margin of the product is derived.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block)
open GaussianRationalHorner (canonical evaluate qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalPowerAlgebra (qmul_commutative)
open FarRightConcat (blockData)
open MarginStepProduct (factor_lower)
open MarginFamilyTable (familyProduct subst_familyProduct family_index_congr
  family_succ_evaluation nonemptyBlocks subst_nonemptyBlocks nonempty_at value_congr)
open MarginFamilyCap (capBlocks subst_capBlocks family_centre_value block_centre_value)
open MarginFamilyLog (floorBlocks subst_floorBlocks familyLogBody family_log)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-! ### Arithmetic of the denominators -/

theorem tail_denominator (D M i : PTm n) : Γ ⊢[PRAAx] D * pw M i * M ≐ D * pw M (succ i) :=
  (by ipra_ring : Γ ⊢[PRAAx] D * pw M i * M ≐ D * (pw M i * M)).eqTrans
    (congrMul (.eqRefl D) (pw_succ M i).eqSymm)

/-- `pred N = (N − (o+1)) + o` for `o < N`. -/
theorem factor_exponent (N o : PTm n) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] pred N ≐ monus N (succ o) + o :=
  (congrPred ((eq_add_of_le ho).eqTrans
    (by ipra_ring : Γ ⊢[PRAAx] succ o + monus N (succ o) ≐ succ (monus N (succ o) + o)))).eqTrans
    (pred_succ _)

theorem factor_denominator (D M N o : PTm n) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] D * pw M (monus N (succ o)) * pw M o ≐ D * pw M (pred N) :=
  (by ipra_ring : Γ ⊢[PRAAx] D * pw M (monus N (succ o)) * pw M o ≐
      D * (pw M (monus N (succ o)) * pw M o)).eqTrans
    (congrMul (.eqRefl D) ((pw_add M _ _).eqSymm.eqTrans
      (congrAp2 powF (factor_exponent N o ho).eqSymm (.eqRefl M))))

/-! ### Removing factors from the top -/

/-- **The partial products, from the top**: `|P_{N−j}(c)| ≥ a/(D·M^j)`. -/
theorem family_tail_lower (inner : PR 2) (outer x N c R S M a D j : PTm n)
    (hj : Γ ⊢[PRAAx] le j N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x N) c) a D) :
    Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x (monus N j)) c) a (D * pw M j) := by
  ipra_qfind_upto j with
    (lower (evaluate (familyProduct inner (Syn.shift outer) (Syn.shift x)
        (monus (Syn.shift N) (var 0))) (Syn.shift c))
      (Syn.shift a) (Syn.shift D * pw (Syn.shift M) (var 0))) (le_QF _ _)
  · exact lower_congr
      (value_congr (family_index_congr inner outer x (monus_zero N).eqSymm) (.eqRefl c))
      (.eqRefl a) ((Common.mul_one_right D).eqSymm.eqTrans (congrMul (.eqRefl D) (pw_zero M).eqSymm))
      low
  · ipra_step [ih, hlt] with [hj, ne, caps, hc, hS, hM, hD]
    have hi := lt_of_lt_of_le hlt hj
    have ht := Common.monus_succ_lt _ (var 0) hi
    exact lower_congr (.eqRefl _) (Common.mul_one_right _) (tail_denominator _ _ _)
      (factor_lower _ _ _ _ _ one (Common.one_le_mul _ _ hD (pw_one_le hM _)) hM (le_refl one)
        (lower_congr
          ((value_congr (family_index_congr inner _ _ (Common.monus_succ_of_lt hi))
            (.eqRefl _)).eqTrans
            (family_succ_evaluation inner _ _ _ _ (nonempty_at inner _ _ _ _ ne ht)))
          (.eqRefl _) (.eqRefl _) ih)
        (block_centre_value inner _ _ _ _ _ _ _ _ ht caps hc hS))

/-- **The partial products**: `|P_k(c)| ≥ a/(D·M^(N−k))` for `k ≤ N`. -/
theorem family_partial_lower (inner : PR 2) (outer x N c R S M a D k : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x N) c) a D) :
    Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x k) c) a (D * pw M (monus N k)) :=
  lower_congr
    (value_congr (family_index_congr inner outer x (Common.monus_monus_of_le hk)) (.eqRefl c))
    (.eqRefl _) (.eqRefl _)
    (family_tail_lower inner outer x N c R S M a D (monus N k) (Common.monus_le_self N k) ne caps
      hc hS hM hD low)

/-! ### One factor -/

/-- **A margin of the product gives a margin of every factor**:
`|S_o(c)| ≥ a/(D·M^(N−1))`. -/
theorem family_factor_lower (inner : PR 2) (outer x N c R S M a D o : PTm n)
    (ho : Γ ⊢[PRAAx] lt o N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x N) c) a D) :
    Γ ⊢[PRAAx] lower (evaluate (block inner outer x o) c) a (D * pw M (pred N)) := by
  have p := family_partial_lower inner outer x N c R S M a D (succ o) ho ne caps hc hS hM hD low
  have e := (family_succ_evaluation inner outer x o c (nonempty_at inner outer x N o ne ho)).eqTrans
    (qmul_commutative _ _)
  exact lower_congr (.eqRefl _) (Common.mul_one_right a) (factor_denominator D M N o ho)
    (factor_lower _ _ a _ (pw M o) one (Common.one_le_mul _ _ hD (pw_one_le hM _))
      (pw_one_le hM o) (le_refl one) (lower_congr e (.eqRefl _) (.eqRefl _) p)
      (family_centre_value inner outer x N c R S M o (le_of_lt ho) ne caps hc hS))

/-- The floors of all factors at once. -/
theorem family_floor_blocks (inner : PR 2) (outer x N c R S M a D : PTm n)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M)
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x N) c) a D) :
    Γ ⊢[PRAAx] floorBlocks inner outer x N c a (D * pw M (pred N)) := by
  unfold floorBlocks
  ipra_enter [ho] with [ne, caps, hc, hS, hM, hD, low]
  exact family_factor_lower inner _ _ _ _ _ _ _ _ _ (var 0) ho ne caps hc hS hM hD low

/-- **The logarithmic derivative of the product at a point with a margin** is the sum of the
logarithmic derivatives of the factors. -/
theorem family_log_of_margin (inner : PR 2) (outer x N c R S M a D : PTm n)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x N) c) a D) :
    Γ ⊢[PRAAx] quotient (deriv (familyProduct inner outer x N) c)
        (evaluate (familyProduct inner outer x N) c) ≐
      GaussianRationalFiniteSum.sum (familyLogBody inner) N (blockData outer x c) :=
  family_log inner outer x N c a (D * pw M (pred N)) N (le_refl N) ne
    (family_floor_blocks inner outer x N c R S M a D ne caps hc hS hM hD low) ha
    (Common.one_le_mul _ _ hD (pw_one_le hM _))

#print axioms family_partial_lower
#print axioms family_factor_lower
#print axioms family_log_of_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyFactor

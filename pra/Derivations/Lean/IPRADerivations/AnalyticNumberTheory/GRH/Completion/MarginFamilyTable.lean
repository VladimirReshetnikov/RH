import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightConcat
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct

/-!
# The product table of a family of tables

A family of coefficient tables is given as in `Foundations.SequenceComposition`: a program
`inner : PR 2`, a list `outer` of indices and a datum `x`; the table with number `o` is
`block inner outer x o = inner(outer_o, x)`. This module defines the table of the product of the
first `k` tables by primitive recursion on `k` (a term):

    `familyProduct inner outer x 0     = unitTable`                (the constant one),
    `familyProduct inner outer x (k+1) = product (familyProduct inner outer x k) (block … k) d_k e_k`,

where `product` is the coefficient convolution `GaussianRationalPolynomialProduct.product` and the
degrees are read off the tables: `d_k = pred (length (familyProduct … k))`,
`e_k = pred (length (block … k))`.

Proved, for arbitrary terms in an arbitrary context:

* `family_zero`, `family_succ`: the two recursion equations;
* `family_nonempty`: the product table is never empty, with no hypothesis;
* `family_length`: `length (familyProduct … k) = 1 + Σ_{o<k} pred (length (block … o))`
  (`degreeSum`), with no hypothesis;
* `family_zero_evaluation`, `family_succ_evaluation`, `family_zero_derivative`,
  `family_succ_derivative`: the value and the derivative of the product table at a point, one
  factor at a time; the successor equations need the table `k` to be nonempty;
* `family_value`: if the tables `o < N` are nonempty (`nonemptyBlocks`), then for `k ≤ N`

      `evaluate (familyProduct … k) z = Π_{o<k} evaluate (block … o) z`

  (`GaussianRationalFiniteProduct.qprod` of `valueBody inner` at the datum
  `FarRightConcat.blockData outer x z`).

Not proved here: nothing is assumed about the tables except, where stated, that they are nonempty
(`nonemptyBlocks`, a hypothesis). Caps, margins and the logarithmic derivative are in
`MarginFamilyCap`, `MarginFamilyFactor`, `MarginFamilyLog`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block)
open GaussianRationalHorner (evaluate horner hornerF horner_zero horner_succ qzero qadd qmul)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qzero_add qmul_zero_left qone_canonical)
open GaussianRationalPolynomialProduct (product product_length product_evaluation subst_product)
open GaussianRationalPolynomialProductDerivative (product_derivative)
open GaussianRationalFiniteProduct (qprod product_zero product_succ)
open FarRightConcat (blockData block_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-! ### Congruence of the two evaluators -/

theorem value_congr {C E z w : PTm n} (hC : Γ ⊢[PRAAx] C ≐ E) (hz : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] evaluate C z ≐ evaluate E w := congrAp3 hornerF (congrFst hC) hC hz

theorem derivative_congr {C E z w : PTm n} (hC : Γ ⊢[PRAAx] C ≐ E) (hz : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] deriv C z ≐ deriv E w :=
  congrAp3 GaussianRationalHornerDerivative.prefixF (congrFst hC) hC hz

/-! ### The constant table one -/

/-- The table of the constant polynomial one: the single coefficient `1`. -/
def unitTable : PTm n := sequence (qone : PTm 2) one zero

@[simp] theorem subst_unitTable {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (unitTable : PTm n) = unitTable := by
  simp [unitTable, one]

theorem unit_length : Γ ⊢[PRAAx] length (unitTable : PTm n) ≐ one := sequence_length _ _ _

theorem unit_entry : Γ ⊢[PRAAx] entry (unitTable : PTm n) zero ≐ qone := by
  simpa only [unitTable, inst2, GaussianRationalReciprocal.qone,
    GaussianRationalHorner.subst_ofGaussian, ComplexLogarithmRemainder.subst_oneCode,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ, one] using
      sequence_decode (Γ := Γ) (qone : PTm 2) (x := zero) (le_refl (one : PTm n))

theorem unit_evaluation (z : PTm n) : Γ ⊢[PRAAx] evaluate (unitTable : PTm n) z ≐ qone :=
  (congrAp3 hornerF unit_length (.eqRefl _) (.eqRefl z)).eqTrans
    ((horner_succ unitTable z zero).eqTrans
      ((qadd_congr ((qmul_congr (horner_zero unitTable z) (.eqRefl z)).eqTrans (qmul_zero_left z))
        unit_entry).eqTrans (qzero_add qone qone_canonical)))

theorem unit_derivative (z : PTm n) : Γ ⊢[PRAAx] deriv (unitTable : PTm n) z ≐ qzero :=
  GaussianRationalHornerDerivative.evaluate_constant unitTable z unit_length

/-! ### The product table -/

/-- Variables `0 = k`, `1 = previous table`, `2 = outer`, `3 = x`. -/
def familyStep (inner : PR 2) : PTm 4 :=
  product (var 1) (block inner (var 2) (var 3) (var 0)) (pred (length (var 1)))
    (pred (length (block inner (var 2) (var 3) (var 0))))

def familyF (inner : PR 2) : PR 3 := recDef unitTable (familyStep inner)

/-- **The table of the product of the tables `block inner outer x o`, `o < k`.** -/
def familyProduct (inner : PR 2) (outer x k : PTm n) : PTm n := ap3 (familyF inner) k outer x

ipra_subst familyProduct

theorem family_zero (inner : PR 2) (outer x : PTm n) :
    Γ ⊢[PRAAx] familyProduct inner outer x zero ≐ unitTable := by
  simpa only [familyProduct, familyF, ap3, subst_unitTable]
    using rec_zero_vecCons (Γ := Γ) (unitTable : PTm 2) (familyStep inner) ![outer, x]

theorem family_succ (inner : PR 2) (outer x k : PTm n) :
    Γ ⊢[PRAAx] familyProduct inner outer x (succ k) ≐
      product (familyProduct inner outer x k) (block inner outer x k)
        (pred (length (familyProduct inner outer x k))) (pred (length (block inner outer x k))) := by
  simpa [familyProduct, familyF, ap3, familyStep]
    using rec_succ_vecCons (Γ := Γ) (unitTable : PTm 2) (familyStep inner) k ![outer, x]

theorem family_index_congr (inner : PR 2) (outer x : PTm n) {k k' : PTm n}
    (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] familyProduct inner outer x k ≐ familyProduct inner outer x k' :=
  congrAp3 (familyF inner) hk (.eqRefl outer) (.eqRefl x)

/-! ### Lengths -/

theorem family_succ_length (inner : PR 2) (outer x k : PTm n) :
    Γ ⊢[PRAAx] length (familyProduct inner outer x (succ k)) ≐
      succ (pred (length (familyProduct inner outer x k)) +
        pred (length (block inner outer x k))) :=
  (congrFst (family_succ inner outer x k)).eqTrans (product_length _ _ _ _)

/-- **The product table is never empty.** -/
theorem family_nonempty (inner : PR 2) (outer x k : PTm n) :
    Γ ⊢[PRAAx] length (familyProduct inner outer x k) ≐
      succ (pred (length (familyProduct inner outer x k))) := by
  refine .orE (zero_or_succ k) ?_ ?_
  · exact Common.pos_of_succ (c := zero)
      ((congrFst ((family_index_congr inner outer x Prf.hyp0).eqTrans
        (family_zero inner outer x))).eqTrans unit_length)
  · exact Common.pos_of_succ
      ((congrFst (family_index_congr inner outer x Prf.hyp0)).eqTrans
        (family_succ_length inner outer x (pred k)))

/-- Variables `0 = o`, `1 = outer`, `2 = x`: the degree of the table `o`. -/
def degreeBody (inner : PR 2) : PTm 3 := pred (length (block inner (var 1) (var 2) (var 0)))

/-- `Σ_{o<k} pred (length (block inner outer x o))`: the sum of the degrees. -/
def degreeSum (inner : PR 2) (outer x k : PTm n) : PTm n :=
  ap3 (sum2F (degreeBody inner)) k outer x

ipra_subst degreeSum

theorem degree_zero (inner : PR 2) (outer x : PTm n) :
    Γ ⊢[PRAAx] degreeSum inner outer x zero ≐ zero := sum2_zero _ _ _

theorem degree_succ (inner : PR 2) (outer x k : PTm n) :
    Γ ⊢[PRAAx] degreeSum inner outer x (succ k) ≐
      degreeSum inner outer x k + pred (length (block inner outer x k)) := by
  simpa [degreeSum, degreeBody, inst3] using sum2_succ (Γ := Γ) (degreeBody inner) k outer x

/-- **The length of the product table**: one more than the sum of the degrees. -/
theorem family_length (inner : PR 2) (outer x k : PTm n) :
    Γ ⊢[PRAAx] length (familyProduct inner outer x k) ≐ succ (degreeSum inner outer x k) := by
  ipra_qfind_at k with
    (length (familyProduct inner (Syn.shift outer) (Syn.shift x) (var 0)) ≐
      succ (degreeSum inner (Syn.shift outer) (Syn.shift x) (var 0)))
  · exact ((congrFst (family_zero inner outer x)).eqTrans unit_length).eqTrans
      (congrSucc (degree_zero inner outer x).eqSymm)
  · exact (family_succ_length inner _ _ (var 0)).eqTrans
      (congrSucc ((congrAdd ((congrPred Prf.hyp0).eqTrans (pred_succ _)) (.eqRefl _)).eqTrans
        (degree_succ inner _ _ (var 0)).eqSymm))

/-! ### Values and derivatives, one factor at a time -/

theorem family_zero_evaluation (inner : PR 2) (outer x z : PTm n) :
    Γ ⊢[PRAAx] evaluate (familyProduct inner outer x zero) z ≐ qone :=
  (value_congr (family_zero inner outer x) (.eqRefl z)).eqTrans (unit_evaluation z)

theorem family_succ_evaluation (inner : PR 2) (outer x k z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (length (block inner outer x k))) :
    Γ ⊢[PRAAx] evaluate (familyProduct inner outer x (succ k)) z ≐
      qmul (evaluate (familyProduct inner outer x k) z) (evaluate (block inner outer x k) z) :=
  (value_congr (family_succ inner outer x k) (.eqRefl z)).eqTrans
    (product_evaluation _ _ _ _ z (family_nonempty inner outer x k) (Common.pos_of_one_le hQ))

theorem family_zero_derivative (inner : PR 2) (outer x z : PTm n) :
    Γ ⊢[PRAAx] deriv (familyProduct inner outer x zero) z ≐ qzero :=
  (derivative_congr (family_zero inner outer x) (.eqRefl z)).eqTrans (unit_derivative z)

theorem family_succ_derivative (inner : PR 2) (outer x k z : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (length (block inner outer x k))) :
    Γ ⊢[PRAAx] deriv (familyProduct inner outer x (succ k)) z ≐
      qadd (qmul (deriv (familyProduct inner outer x k) z) (evaluate (block inner outer x k) z))
        (qmul (evaluate (familyProduct inner outer x k) z) (deriv (block inner outer x k) z)) :=
  (derivative_congr (family_succ inner outer x k) (.eqRefl z)).eqTrans
    (product_derivative _ _ _ _ z (family_nonempty inner outer x k) (Common.pos_of_one_le hQ))

/-! ### The hypothesis that the tables are nonempty -/

/-- Every table `o < N` of the family has at least one coefficient. -/
def nonemptyBlocks (inner : PR 2) (outer x N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    le one (length (block inner (Syn.shift outer) (Syn.shift x) (var 0))))
ipra_subst nonemptyBlocks [Syn.subst_shift, Syn.shift_subst]

theorem nonempty_at (inner : PR 2) (outer x N o : PTm n)
    (h : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] le one (length (block inner outer x o)) := by
  ipra_elim h at o with [ho] using [nonemptyBlocks]

/-! ### The value as a finite product -/

/-- The block read from the datum `((outer, x), z)` is the block. -/
theorem block_at_data (inner : PR 2) (outer x z j : PTm n) :
    Γ ⊢[PRAAx] block inner (fstT (fstT (blockData outer x z))) (sndT (fstT (blockData outer x z))) j ≐
      block inner outer x j :=
  block_congr inner ((congrFst (fst_pair _ _)).eqTrans (fst_pair _ _))
    ((congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)) (.eqRefl j)

/-- At the index `var 0` and the datum `var 1 = ((outer, x), z)`: the value at `z` of the table
`block inner outer x (var 0)`. -/
def valueBody (inner : PR 2) : PTm 2 :=
  evaluate (block inner (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (var 1))

theorem value_body_at (inner : PR 2) (outer x z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (valueBody inner) j (blockData outer x z) ≐
      evaluate (block inner outer x j) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j, blockData outer x z] (valueBody inner) ≐ _
  simp only [valueBody, GaussianRationalHorner.subst_evaluate, subst_block, subst_fstT,
    subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact value_congr (block_at_data inner outer x z j) (snd_pair _ _)

/-- **The value of the product table is the product of the values.** -/
theorem family_value (inner : PR 2) (outer x z N k : PTm n) (hk : Γ ⊢[PRAAx] le k N)
    (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N) :
    Γ ⊢[PRAAx] evaluate (familyProduct inner outer x k) z ≐
      qprod (valueBody inner) k (blockData outer x z) := by
  ipra_qfind_upto k with
    (evaluate (familyProduct inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift z) ≐
      qprod (valueBody inner) (var 0) (blockData (Syn.shift outer) (Syn.shift x) (Syn.shift z)))
  · exact (family_zero_evaluation inner outer x z).eqTrans (product_zero _ _).eqSymm
  · ipra_step [ih, hlt] with [hk, ne]
    exact (family_succ_evaluation inner _ _ (var 0) _
        (nonempty_at inner _ _ _ (var 0) ne (lt_of_lt_of_le hlt hk))).eqTrans
      ((qmul_congr ih (value_body_at inner _ _ _ (var 0)).eqSymm).eqTrans
        (product_succ _ _ _).eqSymm)

#print axioms family_succ
#print axioms family_nonempty
#print axioms family_length
#print axioms family_succ_evaluation
#print axioms family_succ_derivative
#print axioms family_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyTable

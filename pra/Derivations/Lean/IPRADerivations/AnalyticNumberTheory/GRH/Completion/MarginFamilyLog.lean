import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyTable

/-!
# The logarithmic derivative of the product table of a family

For the family `block inner outer x o`, `o < N`, of `MarginFamilyTable` and a point `z`, suppose
every table has a floor at `z` (`floorBlocks`):

    `|block inner outer x o (z)| ≥ a/B`   for every `o < N`,   `1 ≤ a`, `1 ≤ B`

(so every factor is invertible at `z`). Then for `k ≤ N`:

* `family_floor`: `|familyProduct inner outer x k (z)| ≥ a^k/B^k`;
* `family_log`: the logarithmic derivative of the product table is the sum of the logarithmic
  derivatives of the factors,

      `P_k'(z)/P_k(z) = Σ_{o<k} S_o'(z)/S_o(z)`,

  with `P_k = familyProduct inner outer x k`, `S_o = block inner outer x o`; the right side is
  `GaussianRationalFiniteSum.sum (familyLogBody inner) k (blockData outer x z)`, whose term at the
  index `o` is `S_o'(z)/S_o(z)` (`log_body_at`).

The quotient `u/v` is `GaussianRationalQuotientPerturbation.quotient u v = u·reciprocal v` with the
total program `reciprocal`; the floor is what makes `v·reciprocal v = 1`
(`MarginStepProduct.product_log`).

Not proved here (explicit hypotheses): `nonemptyBlocks`, the floors `floorBlocks` of the factors,
`1 ≤ a`, `1 ≤ B`, `k ≤ N`. No floor is derived here; `MarginFamilyFactor` derives the floors from
a margin of the product and the caps of the factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block)
open GaussianRationalHorner (evaluate qzero qadd qmul)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left)
open GaussianRationalLowerBounds (lower lower_congr product_lower reciprocal_identity_of_lower)
open GaussianRationalQuotientPerturbation (quotient)
open JoinNoGoOrder (lower_one)
open FarRightConcat (blockData)
open MarginStepProduct (product_log)
open MarginFamilyTable (familyProduct subst_familyProduct family_succ family_nonempty
  family_zero_evaluation family_succ_evaluation family_zero_derivative nonemptyBlocks
  subst_nonemptyBlocks nonempty_at value_congr derivative_congr block_at_data)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

theorem quotient_congr {u u' v v' : PTm n} (hu : Γ ⊢[PRAAx] u ≐ u') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] quotient u v ≐ quotient u' v' := by
  ipra_congr (quotient (var 0) (var 1) : PTm 2) with [hu, hv]
    using [GaussianRationalQuotientPerturbation.subst_quotient]

/-! ### Floors -/

/-- Every table `o < N` of the family has the floor `a/B` at `z`. -/
def floorBlocks (inner : PR 2) (outer x N z a B : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    lower (evaluate (block inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift z))
      (Syn.shift a) (Syn.shift B))
ipra_subst floorBlocks [Syn.subst_shift, Syn.shift_subst]

theorem floor_at (inner : PR 2) (outer x N z a B o : PTm n)
    (h : Γ ⊢[PRAAx] floorBlocks inner outer x N z a B) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] lower (evaluate (block inner outer x o) z) a B := by
  ipra_elim h at o with [ho] using [floorBlocks]

/-- **The floor of the product table**: `a^k/B^k`. -/
theorem family_floor (inner : PR 2) (outer x N z a B k : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (floors : Γ ⊢[PRAAx] floorBlocks inner outer x N z a B) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer x k) z) (pw a k) (pw B k) := by
  ipra_qfind_upto k with
    (lower (evaluate (familyProduct inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift z))
      (pw (Syn.shift a) (var 0)) (pw (Syn.shift B) (var 0))) (le_QF _ _)
  · exact lower_congr (family_zero_evaluation inner outer x z).eqSymm (pw_zero a).eqSymm
      (pw_zero B).eqSymm lower_one
  · ipra_step [ih, hlt] with [hk, ne, floors, hB]
    have ho := lt_of_lt_of_le hlt hk
    exact lower_congr
      (family_succ_evaluation inner _ _ (var 0) _ (nonempty_at inner _ _ _ (var 0) ne ho)).eqSymm
      (pw_succ _ (var 0)).eqSymm (pw_succ _ (var 0)).eqSymm
      (product_lower _ _ _ _ _ _ (pw_one_le hB (var 0)) hB ih
        (floor_at inner _ _ _ _ _ _ (var 0) floors ho))

/-! ### The sum of the logarithmic derivatives -/

/-- At the index `var 0` and the datum `var 1 = ((outer, x), z)`: the logarithmic derivative at `z`
of the table `block inner outer x (var 0)`. -/
def familyLogBody (inner : PR 2) : PTm 2 :=
  quotient (deriv (block inner (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (var 1)))
    (evaluate (block inner (fstT (fstT (var 1))) (sndT (fstT (var 1))) (var 0)) (sndT (var 1)))

theorem log_body_at (inner : PR 2) (outer x z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (familyLogBody inner) j (blockData outer x z) ≐
      quotient (deriv (block inner outer x j) z) (evaluate (block inner outer x j) z) := by
  change Γ ⊢[PRAAx] Syn.subst ![j, blockData outer x z] (familyLogBody inner) ≐ _
  simp only [familyLogBody, GaussianRationalQuotientPerturbation.subst_quotient,
    GaussianRationalHornerDerivative.subst_evaluate, GaussianRationalHorner.subst_evaluate,
    subst_block, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact quotient_congr (derivative_congr (block_at_data inner outer x z j) (snd_pair _ _))
    (value_congr (block_at_data inner outer x z j) (snd_pair _ _))

/-- **The logarithmic derivative of the product table is the sum of the logarithmic derivatives
of the factors**, where every factor has a floor. -/
theorem family_log (inner : PR 2) (outer x N z a B k : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (floors : Γ ⊢[PRAAx] floorBlocks inner outer x N z a B)
    (ha : Γ ⊢[PRAAx] le one a) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] quotient (deriv (familyProduct inner outer x k) z)
        (evaluate (familyProduct inner outer x k) z) ≐
      GaussianRationalFiniteSum.sum (familyLogBody inner) k (blockData outer x z) := by
  ipra_qfind_upto k with
    (quotient (deriv (familyProduct inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift z))
        (evaluate (familyProduct inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift z)) ≐
      GaussianRationalFiniteSum.sum (familyLogBody inner) (var 0)
        (blockData (Syn.shift outer) (Syn.shift x) (Syn.shift z)))
  · exact ((qmul_congr (family_zero_derivative inner outer x z) (.eqRefl _)).eqTrans
      (qmul_zero_left _)).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
  · ipra_step [ih, hlt] with [hk, ne, floors, ha, hB]
    have ho := lt_of_lt_of_le hlt hk
    have hQ := nonempty_at inner _ _ _ (var 0) ne ho
    refine (quotient_congr (derivative_congr (family_succ inner _ _ (var 0)) (.eqRefl _))
      (value_congr (family_succ inner _ _ (var 0)) (.eqRefl _))).eqTrans ?_
    refine (product_log _ _ _ _ _ (family_nonempty inner _ _ (var 0)) (Common.pos_of_one_le hQ)
      ?_ ?_ ?_).eqTrans
      ((qadd_congr ih (log_body_at inner _ _ _ (var 0)).eqSymm).eqTrans
        (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm)
    · exact reciprocal_identity_of_lower _ _ _ (pw_one_le ha (var 0)) (pw_one_le hB (var 0))
        (family_floor inner _ _ _ _ _ _ (var 0) (le_of_lt ho) ne floors hB)
    · exact reciprocal_identity_of_lower _ _ _ ha hB (floor_at inner _ _ _ _ _ _ (var 0) floors ho)
    · exact reciprocal_identity_of_lower _ _ _ (pw_one_le ha (succ (var 0)))
        (pw_one_le hB (succ (var 0)))
        (lower_congr (value_congr (family_succ inner _ _ (var 0)) (.eqRefl _)) (.eqRefl _)
          (.eqRefl _) (family_floor inner _ _ _ _ _ _ (succ (var 0)) ho ne floors hB))

#print axioms family_floor
#print axioms family_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyLog

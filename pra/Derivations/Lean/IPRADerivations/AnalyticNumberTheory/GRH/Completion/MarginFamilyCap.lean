import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyTable

/-!
# The cap of the product table of a family

For the family `block inner outer x o`, `o < N`, of `MarginFamilyTable`, suppose every table has
the same cap on the same disk (`capBlocks`):

    `|block inner outer x o (c + w)| ≤ M`   for `|w| ≤ R/S`, every `o < N`

(`ChartDictionaryAffine.centreCap … M one`). Then for `k ≤ N`:

* `family_cap_at`: `|familyProduct inner outer x k (c + w)| ≤ M^k` for every `w` with
  `|w| ≤ R/S` (a quantifier-free induction on `k` at a fixed `w`);
* `family_cap`: the same as `centreCap (familyProduct inner outer x k) c R S (M^k) one`;
* `family_centre_value`, `block_centre_value`: the values at the centre, `|·(c)| ≤ M^k` and
  `|block … o (c)| ≤ M`, for a canonical centre;
* `centre_cap_congr`: a cap passes to an equal table.

The cap of the product is `M^k` with `M` a common cap. For caps `M_o` depending on the table, take
`M` to be a common upper bound (the constants of the scheduled tables do not depend on the
ordinal).

Not proved here (explicit hypotheses): `nonemptyBlocks` (the tables are nonempty), `capBlocks`
(the caps of the tables), `k ≤ N`, and for the values at the centre `canonical c` and `1 ≤ S`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block)
open GaussianRationalHorner (canonical evaluate qadd qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product qone_bounded)
open ChartDictionaryAffine (centreCap centre_cap_at subst_centreCap)
open MarginStepProduct (centre_value)
open MarginFamilyTable (familyProduct subst_familyProduct family_zero_evaluation
  family_succ_evaluation nonemptyBlocks subst_nonemptyBlocks nonempty_at value_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A cap passes to an equal table. -/
theorem centre_cap_congr {P P' : PTm n} (c R S A D : PTm n) (h : Γ ⊢[PRAAx] P ≐ P')
    (cap : Γ ⊢[PRAAx] centreCap P c R S A D) : Γ ⊢[PRAAx] centreCap P' c R S A D := by
  unfold centreCap
  ipra_enter [hw] with [h, cap] using [subst_centreCap]
  exact bound_congr (value_congr h (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    (centre_cap_at _ _ _ _ _ _ _ cap hw)

/-- Every table `o < N` of the family is capped by `M` on the disk `|w| ≤ R/S` about `c`. -/
def capBlocks (inner : PR 2) (outer x N c R S M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶
    centreCap (block inner (Syn.shift outer) (Syn.shift x) (var 0)) (Syn.shift c) (Syn.shift R)
      (Syn.shift S) (Syn.shift M) one)
ipra_subst capBlocks [Syn.subst_shift, Syn.shift_subst]

theorem cap_at (inner : PR 2) (outer x N c R S M o : PTm n)
    (h : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M) (ho : Γ ⊢[PRAAx] lt o N) :
    Γ ⊢[PRAAx] centreCap (block inner outer x o) c R S M one := by
  ipra_elim h at o with [ho] using [capBlocks]

/-- **The cap of the product table at one point of the disk.** -/
theorem family_cap_at (inner : PR 2) (outer x N c R S M w k : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hw : Γ ⊢[PRAAx] bounded w R S) :
    Γ ⊢[PRAAx] bounded (evaluate (familyProduct inner outer x k) (qadd c w)) (pw M k) one := by
  ipra_qfind_upto k with
    (bounded (evaluate (familyProduct inner (Syn.shift outer) (Syn.shift x) (var 0))
        (qadd (Syn.shift c) (Syn.shift w))) (pw (Syn.shift M) (var 0)) one) (le_QF _ _)
  · exact bound_congr (family_zero_evaluation inner outer x _).eqSymm (pw_zero M).eqSymm
      (.eqRefl _) qone_bounded
  · ipra_step [ih, hlt] with [hk, ne, caps, hw]
    have ho := lt_of_lt_of_le hlt hk
    exact bound_congr
      (family_succ_evaluation inner _ _ (var 0) _ (nonempty_at inner _ _ _ (var 0) ne ho)).eqSymm
      (pw_succ _ (var 0)).eqSymm (one_mul one)
      (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) ih
        (centre_cap_at _ _ _ _ _ _ _ (cap_at inner _ _ _ _ _ _ _ (var 0) caps ho) hw))

/-- **The cap of the product table**: `M^k` on the common disk. -/
theorem family_cap (inner : PR 2) (outer x N c R S M k : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M) :
    Γ ⊢[PRAAx] centreCap (familyProduct inner outer x k) c R S (pw M k) one := by
  unfold centreCap
  ipra_enter [hw] with [hk, ne, caps]
  exact family_cap_at inner _ _ _ _ _ _ _ (var 0) _ hk ne caps hw

/-- The value of the product table at the centre. -/
theorem family_centre_value (inner : PR 2) (outer x N c R S M k : PTm n)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer x N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (evaluate (familyProduct inner outer x k) c) (pw M k) one :=
  centre_value _ c R S (pw M k) hc hS (family_cap inner outer x N c R S M k hk ne caps)

/-- The value of one table at the centre. -/
theorem block_centre_value (inner : PR 2) (outer x N c R S M o : PTm n)
    (ho : Γ ⊢[PRAAx] lt o N) (caps : Γ ⊢[PRAAx] capBlocks inner outer x N c R S M)
    (hc : Γ ⊢[PRAAx] canonical c) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] bounded (evaluate (block inner outer x o) c) M one :=
  centre_value _ c R S M hc hS (cap_at inner outer x N c R S M o caps ho)

#print axioms family_cap_at
#print axioms family_cap
#print axioms family_centre_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyCap

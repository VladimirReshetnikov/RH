import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightPrincipalClosed
import IPRADerivations.Core.CongruenceTactic

/-!
# The root list of the family of all characters is the untwisted list of the model

`MarginFamilyCharacterMargin.characterRoots q J k kp` is the concatenation
(`Foundations.SequenceComposition.fold`) over the `count q + 1` indices of the family of
`MarginFamilyCharacters`: the root lists `ownRoots q o J k` of the splits of the nonprincipal
tables, `o < count q`, followed by the root list `PrincipalTaylorSplit.roots q J kp` of the split
of the principal table. The rational model of the continued transform takes the list
`append (untwistedRoots q J k) (principalRoots q J u)` (`FarRightPrincipalClosed`). Proved, for
arbitrary terms in an arbitrary context and with no hypothesis:

* `fold_prefix`: for `j ≤ count q` the first `j` blocks of the family are the first `j` blocks of
  `FarRightSums.untwistedRoots` (the two programs agree on the ordinals `o < count q`);
* `character_roots_append`:
  `characterRoots q J k kp ≐ append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)`,
  an equation between the two lists (not only between their root sums);
* `character_roots_model`: for `kp = reportSplitStage q J (reportLength u)`, the stage of the
  split of the principal table of level `u`, the right side is the model's list
  `append (untwistedRoots q J k) (principalRoots q J u)`;
* `character_root_sum`: `rootSum (characterRoots q J k kp) z ≐
  rootSum (untwistedRoots q J k) z + rootSum (PrincipalTaylorSplit.roots q J kp) z`;
* `character_root_sum_model`: the root sum of `characterRoots` is the root sum of the appended
  list (the form used to transport a one-sided bound stated for the model's list).

Not proved here: nothing is said about the entries of the lists.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentRoots

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append subst_append block fold
  fold_zero fold_succ)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianRationalHorner (qadd)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open PrimeRemainderPrincipalLogDerivative (reportLength)
open FarRightConcat (root_sum_append root_sum_congr)
open FarRightSums (ownRoots ordinals levelData subst_levelData rootsF untwistedRoots
  untwisted_block)
open FarRightPrincipalClosed (principalRoots)
open MarginFamilyCharacters (charRootsF charData subst_charData subst_ordinals roots_block
  char_roots_nonprincipal char_roots_principal)
open MarginFamilyCharacterMargin (characterRoots)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem append_congr {A A' B B' : PTm n} (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] append A B ≐ append A' B' := by
  ipra_congr (append (var 0) (var 1) : PTm 2) with [hA, hB] using [subst_append]

/-- **The first `j ≤ count q` blocks of the family are those of the untwisted list.** -/
theorem fold_prefix (q J k kp j : PTm n) (hj : Γ ⊢[PRAAx] le j (count q)) :
    Γ ⊢[PRAAx] fold charRootsF (ordinals (succ (count q))) (charData q J k kp) j ≐
      fold rootsF (ordinals (count q)) (levelData q J k) j := by
  ipra_qfind_upto j with
    (fold charRootsF (ordinals (succ (count (Syn.shift q))))
        (charData (Syn.shift q) (Syn.shift J) (Syn.shift k) (Syn.shift kp)) (var 0) ≐
      fold rootsF (ordinals (count (Syn.shift q)))
        (levelData (Syn.shift q) (Syn.shift J) (Syn.shift k)) (var 0))
  · exact (fold_zero charRootsF _ _).eqTrans (fold_zero rootsF _ _).eqSymm
  · ipra_step [ih, hlt] with [hj]
    have ho := lt_of_lt_of_le hlt hj
    exact (fold_succ charRootsF _ _ (var 0)).eqTrans
      ((append_congr ih
        (((roots_block _ _ _ _ (var 0) (lt_of_lt_of_le ho (le_succ_self _))).eqTrans
          (char_roots_nonprincipal _ _ _ _ _ ho)).eqTrans
          (untwisted_block _ _ _ (var 0) ho).eqSymm)).eqTrans
        (fold_succ rootsF _ _ (var 0)).eqSymm)

/-- **The root list of the family is the untwisted list followed by the principal list.** -/
theorem character_roots_append (q J k kp : PTm n) :
    Γ ⊢[PRAAx] characterRoots q J k kp ≐
      append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp) := by
  unfold characterRoots untwistedRoots
  exact (fold_succ charRootsF _ _ (count q)).eqTrans
    (append_congr (fold_prefix q J k kp (count q) (le_refl _))
      ((roots_block q J k kp (count q) (Order.lt_succ_of_le (le_refl _))).eqTrans
        (char_roots_principal q J k kp)))

/-- **The root list of the family at the report stage of the principal table is the untwisted
list of the model.** -/
theorem character_roots_model (q J k u : PTm n) :
    Γ ⊢[PRAAx] characterRoots q J k (reportSplitStage q J (reportLength u)) ≐
      append (untwistedRoots q J k) (principalRoots q J u) :=
  character_roots_append q J k (reportSplitStage q J (reportLength u))

/-- **The root sum of the family's list is the root sum of the appended list.** -/
theorem character_root_sum_model (q J k kp z : PTm n) :
    Γ ⊢[PRAAx] rootSum (characterRoots q J k kp) (length (characterRoots q J k kp)) z ≐
      rootSum (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))
        (length (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp))) z :=
  root_sum_congr (character_roots_append q J k kp) (congrFst (character_roots_append q J k kp))
    (.eqRefl z)

/-- **The root sum of the family's list**: the nonprincipal part plus the principal part. -/
theorem character_root_sum (q J k kp z : PTm n) :
    Γ ⊢[PRAAx] rootSum (characterRoots q J k kp) (length (characterRoots q J k kp)) z ≐
      qadd (rootSum (untwistedRoots q J k) (length (untwistedRoots q J k)) z)
        (rootSum (PrincipalTaylorSplit.roots q J kp)
          (length (PrincipalTaylorSplit.roots q J kp)) z) :=
  (character_root_sum_model q J k kp z).eqTrans (root_sum_append _ _ z)

#print axioms fold_prefix
#print axioms character_roots_append
#print axioms character_roots_model
#print axioms character_root_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentRoots

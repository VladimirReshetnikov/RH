import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightSums
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalPoleChart
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformValueBound
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative

/-!
# The family of the scheduled tables of all characters modulo `q`

The characters modulo `q` give `count q + 1` scheduled Taylor tables in the chart `J`:

* for each nonprincipal ordinal `o < count q` the table `FarRightSums.ownTable q o J k`
  (`NonprincipalExponentTaylorSplit.source … J (k+1)`, the table that the split of stage `k`
  factors, with root list `FarRightSums.ownRoots q o J k`);
* the principal table `PrincipalTaylorSplit.source q J (kp+1)` of `(s − 1)·L(s, χ₀)`, with root list
  `PrincipalTaylorSplit.roots q J kp`. Its stage `kp` is independent of `k` (the far-right identity
  uses a report stage for the principal table).

This module packs them into one family in the format of `MarginFamilyTable`: the program
`charTableF`, the index list `ordinals (count q + 1)` and the datum `charData q J k kp`; the table
with index `o` is `charTable q o J k kp`, equal to `ownTable q o J k` for `o < count q`
(`char_table_nonprincipal`) and to the principal table for `o = count q` (`char_table_principal`).
`charRootsF` is the same for the root lists.

Proved:

* `char_block`, `block_cases`, `roots_block`, `roots_cases`: the blocks of the two families;
* `character_nonempty`, `character_degree`: the tables are nonempty and the sum of their degrees
  is at least one;
* `nonprincipal_centre_cap`, `principal_centre_cap`: the stage-independent caps
  `RetainedTaylorUniformValueBound.scheduled_bound` (`|·| ≤ cap q J` on the canonical points of
  the disk of radius `innerNumerator J/128`) and `PrincipalRightUniformDerivative.scheduled_bound`
  (`|·| ≤ normCap q J` on radius `innerNumerator J/8`) converted to the format
  `ChartDictionaryAffine.centreCap` about a point `x`: if `|x| ≤ Rn/128` and
  `Rn·Dc + 128 ≤ innerNumerator J·Dc` (resp. `|x| ≤ Rp/8`, `Rp·Dc + 8 ≤ innerNumerator J·Dc`),
  then the table is capped on `|w| ≤ 1/Dc` about `x`;
* `character_caps`: all `count q + 1` tables are capped by `charCap q J = cap q J + normCap q J`
  on `|w| ≤ 1/Dc` about `x` (`MarginFamilyCap.capBlocks`). `charCap q J` does not depend on the
  stages `k`, `kp`.

Not proved here (explicit hypotheses): `q = succ (pred q)`, the position of `x` in the two inner
disks (`hxn`, `hxp`) and the two inequalities `fitn`, `fitp` between the radii. For `|x| ≤ anchor J
− 1` and `Dc = 2` they read `256·anchor J − 128 ≤ 2·innerNumerator J` and
`16·anchor J − 8 ≤ 2·innerNumerator J`, which hold for the two `innerNumerator`s
(`128·anchor J − 2` and `8·anchor J − 3`); this arithmetic is not carried out here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyCharacters

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length block subst_block)
open GaussianRationalHorner (canonical evaluate qadd qadd_canonical)
open GaussianRationalMetric (bounded)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalPowerDifference (bounded_sum_same)
open GeneratedExponentTables (count)
open QuadraticTaylorSplit (horizon)
open ChartDictionaryAffine (centreCap subst_centreCap)
open PrincipalPoleChart (pole_table_degree)
open FarRightSums (ownTable ownRoots own_roots_congr ordinals ordinal_at)
open MarginFamilyTable (degreeSum degree_succ nonemptyBlocks)
open MarginFamilyCap (capBlocks centre_cap_congr)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### Substitution and congruence for the terms of `FarRightSums` -/

ipra_subst ownTable [NonprincipalExponentTaylorSplit.subst_source,
  GeneratedExponentTables.subst_block]
ipra_subst ordinals

theorem own_table_congr {q q' o o' J J' k k' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q')
    (ho : Γ ⊢[PRAAx] o ≐ o') (hJ : Γ ⊢[PRAAx] J ≐ J') (hk : Γ ⊢[PRAAx] k ≐ k') :
    Γ ⊢[PRAAx] ownTable q o J k ≐ ownTable q' o' J' k' := by
  ipra_congr (ownTable (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hq, ho, hJ, hk]

/-! ### The two families -/

/-- The table with index `o`: the table of the nonprincipal ordinal `o` for `o < count q`, the
principal table otherwise. -/
def charTable (q o J k kp : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus (count q) o))
    (PrincipalTaylorSplit.source q J (succ kp)) (ownTable q o J k)

/-- The root list with index `o`. -/
def charRoots (q o J k kp : PTm n) : PTm n :=
  RationalArithmetic.select (Signum.sg (monus (count q) o))
    (PrincipalTaylorSplit.roots q J kp) (ownRoots q o J k)

ipra_subst charTable [Signum.sg]
ipra_subst charRoots [Signum.sg]

theorem char_table_congr {q q' o o' J J' k k' kp kp' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q')
    (ho : Γ ⊢[PRAAx] o ≐ o') (hJ : Γ ⊢[PRAAx] J ≐ J') (hk : Γ ⊢[PRAAx] k ≐ k')
    (hkp : Γ ⊢[PRAAx] kp ≐ kp') :
    Γ ⊢[PRAAx] charTable q o J k kp ≐ charTable q' o' J' k' kp' := by
  ipra_congr (charTable (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hq, ho, hJ, hk, hkp]

theorem char_roots_congr {q q' o o' J J' k k' kp kp' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q')
    (ho : Γ ⊢[PRAAx] o ≐ o') (hJ : Γ ⊢[PRAAx] J ≐ J') (hk : Γ ⊢[PRAAx] k ≐ k')
    (hkp : Γ ⊢[PRAAx] kp ≐ kp') :
    Γ ⊢[PRAAx] charRoots q o J k kp ≐ charRoots q' o' J' k' kp' := by
  ipra_congr (charRoots (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with [hq, ho, hJ, hk, hkp]

theorem char_table_nonprincipal (q o J k kp : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] charTable q o J k kp ≐ ownTable q o J k :=
  RationalArithmetic.select_one _ _ _ (Totatives.sg_lt ho)

theorem char_table_principal (q J k kp : PTm n) :
    Γ ⊢[PRAAx] charTable q (count q) J k kp ≐ PrincipalTaylorSplit.source q J (succ kp) :=
  RationalArithmetic.select_zero _ _ _ (Totatives.sg_le (le_refl (count q)))

theorem char_roots_nonprincipal (q o J k kp : PTm n) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] charRoots q o J k kp ≐ ownRoots q o J k :=
  RationalArithmetic.select_one _ _ _ (Totatives.sg_lt ho)

theorem char_roots_principal (q J k kp : PTm n) :
    Γ ⊢[PRAAx] charRoots q (count q) J k kp ≐ PrincipalTaylorSplit.roots q J kp :=
  RationalArithmetic.select_zero _ _ _ (Totatives.sg_le (le_refl (count q)))

/-- The datum `(q, (J, (k, kp)))` of the two programs. -/
def charData (q J k kp : PTm n) : PTm n := pairT q (pairT J (pairT k kp))

ipra_subst charData

def charTableAt (o y : PTm n) : PTm n :=
  charTable (fstT y) o (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y)))

def charRootsAt (o y : PTm n) : PTm n :=
  charRoots (fstT y) o (fstT (sndT y)) (fstT (sndT (sndT y))) (sndT (sndT (sndT y)))

ipra_subst charTableAt
ipra_subst charRootsAt

/-- **The program of the tables of all characters.** -/
def charTableF : PR 2 := PTm.toPR (charTableAt (var 0) (var 1) : PTm 2)

/-- **The program of the root lists of all characters.** -/
def charRootsF : PR 2 := PTm.toPR (charRootsAt (var 0) (var 1) : PTm 2)

theorem char_table_program (o q J k kp : PTm n) :
    Γ ⊢[PRAAx] ap2 charTableF o (charData q J k kp) ≐ charTable q o J k kp := by
  have run : Γ ⊢[PRAAx] ap2 charTableF o (charData q J k kp) ≐
      charTableAt o (charData q J k kp) := by
    simpa only [charTableF, ap2, subst_charTableAt, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (charTableAt (var 0) (var 1) : PTm 2) ![o, charData q J k kp]
  have r₁ : Γ ⊢[PRAAx] sndT (charData q J k kp) ≐ pairT J (pairT k kp) := snd_pair _ _
  have r₂ : Γ ⊢[PRAAx] sndT (sndT (charData q J k kp)) ≐ pairT k kp :=
    (congrSnd r₁).eqTrans (snd_pair _ _)
  exact run.eqTrans (char_table_congr (fst_pair _ _) (.eqRefl o)
    ((congrFst r₁).eqTrans (fst_pair _ _)) ((congrFst r₂).eqTrans (fst_pair _ _))
    ((congrSnd r₂).eqTrans (snd_pair _ _)))

theorem char_roots_program (o q J k kp : PTm n) :
    Γ ⊢[PRAAx] ap2 charRootsF o (charData q J k kp) ≐ charRoots q o J k kp := by
  have run : Γ ⊢[PRAAx] ap2 charRootsF o (charData q J k kp) ≐
      charRootsAt o (charData q J k kp) := by
    simpa only [charRootsF, ap2, subst_charRootsAt, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using
      toPR_eq (Γ := Γ) (charRootsAt (var 0) (var 1) : PTm 2) ![o, charData q J k kp]
  have r₁ : Γ ⊢[PRAAx] sndT (charData q J k kp) ≐ pairT J (pairT k kp) := snd_pair _ _
  have r₂ : Γ ⊢[PRAAx] sndT (sndT (charData q J k kp)) ≐ pairT k kp :=
    (congrSnd r₁).eqTrans (snd_pair _ _)
  exact run.eqTrans (char_roots_congr (fst_pair _ _) (.eqRefl o)
    ((congrFst r₁).eqTrans (fst_pair _ _)) ((congrFst r₂).eqTrans (fst_pair _ _))
    ((congrSnd r₂).eqTrans (snd_pair _ _)))

/-! ### The blocks -/

theorem char_block (q J k kp o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] block charTableF (ordinals (succ (count q))) (charData q J k kp) o ≐
      charTable q o J k kp :=
  (congrAp2 charTableF (ordinal_at (succ (count q)) o ho) (.eqRefl _)).eqTrans
    (char_table_program o q J k kp)

theorem roots_block (q J k kp o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] block charRootsF (ordinals (succ (count q))) (charData q J k kp) o ≐
      charRoots q o J k kp :=
  (congrAp2 charRootsF (ordinal_at (succ (count q)) o ho) (.eqRefl _)).eqTrans
    (char_roots_program o q J k kp)

/-- A table of the family is the table of a nonprincipal ordinal or the principal table. -/
theorem block_cases (q J k kp o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] (lt o (count q) ⋏
        (block charTableF (ordinals (succ (count q))) (charData q J k kp) o ≐ ownTable q o J k)) ⋎
      (block charTableF (ordinals (succ (count q))) (charData q J k kp) o ≐
        PrincipalTaylorSplit.source q J (succ kp)) := by
  refine .orE (lt_succ_cases ho) ?_ ?_
  · exact .orI₁ (.andI Prf.hyp0 ((char_block q J k kp o ho.wk).eqTrans
      (char_table_nonprincipal q o J k kp Prf.hyp0)))
  · exact .orI₂ ((char_block q J k kp o ho.wk).eqTrans
      ((char_table_congr (.eqRefl q) Prf.hyp0 (.eqRefl J) (.eqRefl k) (.eqRefl kp)).eqTrans
        (char_table_principal q J k kp)))

/-- A root list of the family is the list of a nonprincipal ordinal or the principal list. -/
theorem roots_cases (q J k kp o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] (lt o (count q) ⋏
        (block charRootsF (ordinals (succ (count q))) (charData q J k kp) o ≐ ownRoots q o J k)) ⋎
      (block charRootsF (ordinals (succ (count q))) (charData q J k kp) o ≐
        PrincipalTaylorSplit.roots q J kp) := by
  refine .orE (lt_succ_cases ho) ?_ ?_
  · exact .orI₁ (.andI Prf.hyp0 ((roots_block q J k kp o ho.wk).eqTrans
      (char_roots_nonprincipal q o J k kp Prf.hyp0)))
  · exact .orI₂ ((roots_block q J k kp o ho.wk).eqTrans
      ((char_roots_congr (.eqRefl q) Prf.hyp0 (.eqRefl J) (.eqRefl k) (.eqRefl kp)).eqTrans
        (char_roots_principal q J k kp)))

/-! ### Lengths and degrees -/

theorem char_block_nonempty (q J k kp o : PTm n) (ho : Γ ⊢[PRAAx] lt o (succ (count q))) :
    Γ ⊢[PRAAx] le one
      (length (block charTableF (ordinals (succ (count q))) (charData q J k kp) o)) := by
  refine .orE (block_cases q J k kp o ho) ?_ ?_
  · ipra_branch hb
    exact le_congr (.eqRefl _)
      ((congrFst hb.andE₂).eqTrans
        (NonprincipalExponentTaylorSplit.source_length _ _ _ _ _)).eqSymm (Common.one_le_succ _)
  · ipra_branch hb
    exact le_congr (.eqRefl _)
      ((congrFst hb).eqTrans (PrincipalTaylorSplit.source_length _ _ _)).eqSymm
      (Common.one_le_succ _)

/-- **The tables of all characters are nonempty.** -/
theorem character_nonempty (q J k kp : PTm n) :
    Γ ⊢[PRAAx] nonemptyBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) := by
  unfold nonemptyBlocks
  ipra_enter [ho]
  exact char_block_nonempty _ _ _ _ (var 0) ho

/-- **The degree of the product of the tables of all characters is at least one.** -/
theorem character_degree (q J k kp : PTm n) :
    Γ ⊢[PRAAx] le one
      (degreeSum charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q))) := by
  have eb : Γ ⊢[PRAAx] block charTableF (ordinals (succ (count q))) (charData q J k kp) (count q) ≐
      PrincipalTaylorSplit.source q J (succ kp) :=
    (char_block q J k kp (count q) (Order.lt_succ_of_le (le_refl _))).eqTrans
      (char_table_principal q J k kp)
  have ed : Γ ⊢[PRAAx]
      pred (length (block charTableF (ordinals (succ (count q))) (charData q J k kp) (count q))) ≐
        horizon q J (succ kp) :=
    (congrPred ((congrFst eb).eqTrans (PrincipalTaylorSplit.source_length q J (succ kp)))).eqTrans
      (pred_succ _)
  exact le_congr (.eqRefl _) (degree_succ charTableF _ _ (count q)).eqSymm
    (le_trans (le_congr (.eqRefl _) ed.eqSymm (pole_table_degree q J (succ kp)))
      (le_add_left _ _))

/-! ### The caps: conversion to `centreCap` -/

/-- A point within `1/Dc` of a point of the disk of radius `Rx/B` lies in the disk of radius
`I/B` if `Rx·Dc + B ≤ I·Dc`. -/
theorem disk_point (x w Rx Dc I B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hx : Γ ⊢[PRAAx] bounded x Rx B)
    (hw : Γ ⊢[PRAAx] bounded w one Dc) (fit : Γ ⊢[PRAAx] le (Rx*Dc+B) (I*Dc)) :
    Γ ⊢[PRAAx] bounded (qadd x w) I B :=
  have hBD : Γ ⊢[PRAAx] le one (B*Dc) := Common.one_le_mul _ _ hB hDc
  bounded_radius_mono _ (Rx*Dc+B) (B*Dc) I B hBD hB (by ipra_le (𝔞 B) * sl fit)
    (bounded_sum_same _ _ _ _ _ hBD
      (bounded_radius_mono x Rx B (Rx*Dc) (B*Dc) hB hBD
        (le_of_eq_add (d := zero) (by ipra_ring)) hx)
      (bounded_radius_mono w one Dc B (B*Dc) hDc hBD
        (le_of_eq_add (d := zero) (by ipra_ring)) hw))

/-- The stage-independent cap of a nonprincipal table plus that of the principal table. -/
def charCap (q J : PTm n) : PTm n :=
  RetainedTaylorUniformValueBound.cap q J + PrincipalRightUniformDerivative.normCap q J

ipra_subst charCap

theorem nonprincipal_cap_point (q o J k x w Rn Dc : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hDc : Γ ⊢[PRAAx] le one Dc) (hx : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (hw : Γ ⊢[PRAAx] bounded w one Dc)
    (fit : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] bounded (evaluate (ownTable q o J k) (qadd x w)) (charCap q J) one :=
  bounded_radius_mono_same (le_refl one)
    (le_add_right (RetainedTaylorUniformValueBound.cap q J)
      (PrincipalRightUniformDerivative.normCap q J))
    (RetainedTaylorUniformValueBound.scheduled_bound q o J (succ k) (qadd x w)
      (.andI hq (.andI ho (.andI (qadd_canonical _ _)
        (disk_point x w Rn Dc _ (num 128) (Common.one_le_succ (num 127)) hDc hx hw fit)))))

theorem principal_cap_point (q J kp x w Rp Dc : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hx : Γ ⊢[PRAAx] bounded x Rp (num 8)) (hw : Γ ⊢[PRAAx] bounded w one Dc)
    (fit : Γ ⊢[PRAAx] le (Rp*Dc+num 8) (PrincipalRightUniformDerivative.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] bounded (evaluate (PrincipalTaylorSplit.source q J kp) (qadd x w)) (charCap q J)
      one :=
  bounded_radius_mono_same (le_refl one)
    (le_add_left (PrincipalRightUniformDerivative.normCap q J)
      (RetainedTaylorUniformValueBound.cap q J))
    (PrincipalRightUniformDerivative.scheduled_bound q J kp (qadd x w) hq
      (disk_point x w Rp Dc _ (num 8) (Common.one_le_succ (num 7)) hDc hx hw fit)
      (qadd_canonical _ _))

/-- **The cap of a nonprincipal scheduled table in `centreCap` format.** -/
theorem nonprincipal_centre_cap (q o J k x Rn Dc : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hDc : Γ ⊢[PRAAx] le one Dc) (hx : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (fit : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] centreCap (ownTable q o J k) x one Dc (charCap q J) one := by
  unfold centreCap
  ipra_enter [hw] with [hq, ho, hDc, hx, fit]
  exact nonprincipal_cap_point _ _ _ _ _ (var 0) _ _ hq ho hDc hx hw fit

/-- **The cap of the principal scheduled table in `centreCap` format.** -/
theorem principal_centre_cap (q J kp x Rp Dc : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hx : Γ ⊢[PRAAx] bounded x Rp (num 8))
    (fit : Γ ⊢[PRAAx] le (Rp*Dc+num 8) (PrincipalRightUniformDerivative.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] centreCap (PrincipalTaylorSplit.source q J kp) x one Dc (charCap q J) one := by
  unfold centreCap
  ipra_enter [hw] with [hq, hDc, hx, fit]
  exact principal_cap_point _ _ _ _ (var 0) _ _ hq hDc hx hw fit

theorem char_block_cap (q J k kp x Rn Rp Dc o : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hxn : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (hxp : Γ ⊢[PRAAx] bounded x Rp (num 8))
    (fitp : Γ ⊢[PRAAx] le (Rp*Dc+num 8) (PrincipalRightUniformDerivative.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] centreCap (block charTableF (ordinals (succ (count q))) (charData q J k kp) o) x
      one Dc (charCap q J) one := by
  refine .orE (block_cases q J k kp o ho) ?_ ?_
  · ipra_branch hb with [hq, hDc, hxn, fitn]
    exact centre_cap_congr _ _ _ _ _ hb.andE₂.eqSymm
      (nonprincipal_centre_cap q o J k x Rn Dc hq hb.andE₁ hDc hxn fitn)
  · ipra_branch hb with [hq, hDc, hxp, fitp]
    exact centre_cap_congr _ _ _ _ _ hb.eqSymm
      (principal_centre_cap q J (succ kp) x Rp Dc (Common.one_le_of_pos hq) hDc hxp fitp)

/-- **The caps of the tables of all characters**, with the stage-independent constant
`charCap q J`. -/
theorem character_caps (q J k kp x Rn Rp Dc : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hxn : Γ ⊢[PRAAx] bounded x Rn (num 128))
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (hxp : Γ ⊢[PRAAx] bounded x Rp (num 8))
    (fitp : Γ ⊢[PRAAx] le (Rp*Dc+num 8) (PrincipalRightUniformDerivative.innerNumerator J*Dc)) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J) := by
  unfold capBlocks
  ipra_enter [ho] with [hq, hDc, hxn, fitn, hxp, fitp]
  exact char_block_cap _ _ _ _ _ _ _ _ (var 0) ho hq hDc hxn fitn hxp fitp

#print axioms char_table_program
#print axioms block_cases
#print axioms character_nonempty
#print axioms character_degree
#print axioms nonprincipal_centre_cap
#print axioms principal_centre_cap
#print axioms character_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyCharacters

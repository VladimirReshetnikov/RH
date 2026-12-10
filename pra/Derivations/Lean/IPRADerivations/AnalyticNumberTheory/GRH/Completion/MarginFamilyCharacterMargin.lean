import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacters
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyPropagation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalPoleGerm

/-!
# Margin propagation for the product of the tables of all characters modulo `q`

`characterTable q J k kp` is the product table (`MarginFamilyTable.familyProduct`) of the
`count q + 1` scheduled tables of `MarginFamilyCharacters`: the nonprincipal tables of stage `k + 1`
and the principal table of stage `kp + 1`. `characterRoots q J k kp` is the concatenation of their
root lists (`Foundations.SequenceComposition.fold`). Their common cap is the stage-independent
`M = charCap q J`, so the cap of the product is `M^(count q + 1)`.

Mesh: points `c(i, x)` with `c(i+1, x) = c(i, x) − h`, canonical, in the two inner disks
(`pointSchema`: `|c(i, x)| ≤ Rn/128` and `≤ Rp/8`), with `Rn·Dc + 128 ≤ innerNumerator J·Dc` and
`Rp·Dc + 8 ≤ innerNumerator J·Dc` for the two `innerNumerator`s. `q, J, k, kp` and the constants
`a, D, Gn, Gd, Dc, A, E` are programs of one datum `x`.

* `character_mesh`: `pointSchema` gives the mesh hypotheses of `MarginFamilyPropagation`;
* `character_margin_propagation`: from the margin `|P(c(0, x))| ≥ a/D` of the product
  `P = characterTable …` and, at each `i < Nm`, the one-sided bound
  `Re (h·Σ_χ S_χ'(c(i, x))/S_χ(c(i, x))) ≤ Gn/Gd` under the margins at all `j ≤ i`
  (`MarginFamilyPropagation.familyLogSchema`), the margin at every `j ≤ Nm`:

      `|P(c(j, x))| ≥ (a/D)·(1 − Gn/Gd)^j − j·8·Dc²·M^(count q + 1)·(A/E)²`;

* `character_margin_propagation_roots`: the same from the root sums: at each `i < Nm`, under the
  margins at all `j ≤ i` (`MarginFamilyPropagation.rootLogSchema`), every table is within `Ee/Ek`
  of the root sum of its list at `c(i, x)` and
  `Re (h·Σ_{r ∈ characterRoots} 1/(c(i, x) − r)) ≤ Gn/Gd`; the bound used is
  `(A·(count q + 1)·Ee·Gd + Gn·E·Ek)/(E·Ek·Gd)`;
* `character_factor_lower`: at a canonical point `x` with the caps, `|P(x)| ≥ a/D` gives
  `|S_χ(x)| ≥ a/(D·M^(count q))` for every table;
* `character_apart_nonprincipal`, `character_apart_principal`: hence every root of the split of
  a nonprincipal table (`ownRoots q o J k`) and of the principal table
  (`PrincipalTaylorSplit.roots q J kp`) is at distance at least `e/F` from `x`, if
  `2·Dc·e ≤ F` and `(8·Dc·M·e·2^(k+1) + F)·D·M^(count q) < a·2^(k+1)·F` (resp. with `kp`). By
  `MarginFamilyApart.gap_of_room` this holds for `e/F = a/(32·Dc·M·D·M^(count q))` once
  `2·D·M^(count q) ≤ a·2^(k+1)`.

Not proved here (explicit hypotheses): `q = succ (pred q)`; positivity of the constants;
`|h| ≤ A/E`, `2·Dc·A ≤ E`, `Gn ≤ Gd`; the two radius inequalities; `pointSchema`; the start margin;
the one-sided bounds (`familyLogSchema`), and in the root form the closeness of each table to its
root list (inside `rootLogSchema`; for the scheduled splits it is
`SplitLogDerivScheduled.nonprincipal_log_derivative`/`principal_log_derivative`, which need the
margin of the factor, its slope and `2B ≤ 2^(k+1)`: this composition is not carried out here);
for the apartness the success tags of the splits, `|x| ≤ anchor J` and the gap inequality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyCharacterMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length block fold)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open TubeMarksNodes (factorsApart)
open FarRightSums (ownTable ownRoots ordinals)
open MarginStepApart (nonprincipal_apart principal_apart)
open MarginStepClosedForm (marginNum marginDen closedNum closedDen)
open MarginFamilyTable (familyProduct subst_familyProduct value_congr)
open MarginFamilyCap (capBlocks cap_at centre_cap_congr)
open MarginFamilyFactor (family_factor_lower)
open MarginFamilyPropagation (familyMesh subst_familyMesh familyMeshSchema familyLogSchema
  rootLogSchema transferNum transferDen family_margin_propagation
  family_margin_propagation_roots)
open MarginFamilyCharacters (charTableF charRootsF charData subst_charData subst_ordinals charCap
  subst_charCap char_block char_table_nonprincipal char_table_principal character_nonempty
  character_degree character_caps)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The product table and the concatenated root list -/

/-- **The product table of the tables of all characters modulo `q`.** -/
def characterTable (q J k kp : PTm n) : PTm n :=
  familyProduct charTableF (ordinals (succ (count q))) (charData q J k kp) (succ (count q))

/-- **The concatenated root list of the splits of the tables of all characters modulo `q`.** -/
def characterRoots (q J k kp : PTm n) : PTm n :=
  fold charRootsF (ordinals (succ (count q))) (charData q J k kp) (succ (count q))

theorem cap_positive (q J : PTm n) : Γ ⊢[PRAAx] le one (charCap q J) :=
  le_trans (PrincipalPoleGerm.norm_cap_positive q J) (le_add_left _ _)

/-! ### The programs of the datum -/

theorem outer_at (q : PTm 1) (x : PTm n) :
    inst1 (ordinals (succ (count q))) x = ordinals (succ (count (inst1 q x))) := by
  simp [inst1]

theorem data_at (q J k kp : PTm 1) (x : PTm n) :
    inst1 (charData q J k kp) x = charData (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) := by
  simp [inst1]

theorem size_at (q : PTm 1) (x : PTm n) :
    inst1 (succ (count q)) x = succ (count (inst1 q x)) := by
  simp [inst1]

theorem cap_program (q J : PTm 1) (x : PTm n) :
    inst1 (charCap q J) x = charCap (inst1 q x) (inst1 J x) := by
  simp [inst1]

/-! ### The mesh -/

/-- The step equation and the position of the `i`-th mesh point: canonical, in the inner disk of
the nonprincipal tables (radius `Rn/128`) and of the principal table (radius `Rp/8`). -/
def pointStage (c : PTm 2) (h Rn Rp i x : PTm n) : Fm PTm n :=
  (qsub (inst2 c i x) h ≐ inst2 c (succ i) x) ⋏
  (canonical (inst2 c i x) ⋏
    (bounded (inst2 c i x) Rn (num 128) ⋏ bounded (inst2 c i x) Rp (num 8)))
ipra_subst pointStage

/-- `pointStage` at every `i < Nm`. -/
def pointSchema (c : PTm 2) (h Rn Rp Nm x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift Nm) ⟶
    pointStage c (Syn.shift h) (Syn.shift Rn) (Syn.shift Rp) (var 0) (Syn.shift x))
ipra_subst pointSchema [Syn.subst_shift, Syn.shift_subst]

theorem point_at (c : PTm 2) (h Rn Rp Nm x i : PTm n)
    (H : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x) (hi : Γ ⊢[PRAAx] lt i Nm) :
    Γ ⊢[PRAAx] pointStage c h Rn Rp i x := by
  ipra_elim H at i with [hi] using [pointSchema]

/-- **The mesh hypotheses of the propagation**, from the positions of the mesh points and the
stage-independent caps. -/
theorem character_mesh (c : PTm 2) (q J k kp h Rn Rp Dc Nm x : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hDc : Γ ⊢[PRAAx] le one Dc)
    (fitn : Γ ⊢[PRAAx] le (Rn*Dc+num 128) (RetainedTaylorDegreeBudget.innerNumerator J*Dc))
    (fitp : Γ ⊢[PRAAx] le (Rp*Dc+num 8) (PrincipalRightUniformDerivative.innerNumerator J*Dc))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x) :
    Γ ⊢[PRAAx] familyMeshSchema charTableF c (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) h Dc (charCap q J) Nm x := by
  unfold familyMeshSchema
  ipra_enter [hlt] with [hq, hDc, fitn, fitp, points]
  have p := point_at c _ _ _ _ _ (var 0) points hlt
  unfold familyMesh
  exact .andI p.andE₁ (.andI p.andE₂.andE₁
    (character_caps _ _ _ _ _ _ _ _ hq hDc p.andE₂.andE₂.andE₁ fitn p.andE₂.andE₂.andE₂ fitp))

/-! ### The propagation -/

/-- **Margin propagation for the product of the tables of all characters**, from the one-sided
bound of the sum of the logarithmic derivatives. -/
theorem character_margin_propagation (c : PTm 2) (q J k kp a D Gn Gd Dc A E : PTm 1)
    (h Rn Rp Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hG : Γ ⊢[PRAAx] le (inst1 Gn x) (inst1 Gd x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le (Rp*inst1 Dc x+num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*inst1 Dc x))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (logs : Γ ⊢[PRAAx] familyLogSchema charTableF c
      (closedNum a D Gn Gd Dc A E (pw (charCap q J) (succ (count q)))) (closedDen D Gd E)
      (ordinals (succ (count q))) (charData q J k kp) (succ (count q)) h (inst1 Gn x)
      (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c j x))
      (marginNum (inst1 a x) (inst1 D x) (inst1 Gn x) (inst1 Gd x) (inst1 Dc x) (inst1 A x)
        (inst1 E x) (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))) j)
      (marginDen (inst1 D x) (inst1 Gd x) (inst1 E x) j) := by
  have r := family_margin_propagation charTableF c (ordinals (succ (count q)))
    (charData q J k kp) (succ (count q)) a D Gn Gd Dc A E (charCap q J) h Nm x j hj
    (by rw [outer_at, data_at, size_at]; exact character_nonempty _ _ _ _)
    (by rw [outer_at, data_at, size_at]; exact character_degree _ _ _ _)
    hDc hE hA (by rw [cap_program]; exact cap_positive _ _) hh hhalf hD hGd hG
    (by rw [outer_at, data_at, size_at]; exact start)
    (by rw [outer_at, data_at, size_at, cap_program]
        exact character_mesh c _ _ _ _ h Rn Rp _ Nm x hq hDc fitn fitp points)
    logs
  rw [outer_at, data_at, size_at, cap_program] at r
  exact r

/-- **Margin propagation for the product of the tables of all characters**, from the one-sided
bound of the root sum of the concatenated root list. -/
theorem character_margin_propagation_roots (c : PTm 2)
    (q J k kp a D Gn Gd Dc A E Ee Ek : PTm 1) (h Rn Rp Nm x j : PTm n)
    (hj : Γ ⊢[PRAAx] le j Nm)
    (hq : Γ ⊢[PRAAx] inst1 q x ≐ succ (pred (inst1 q x)))
    (hDc : Γ ⊢[PRAAx] le one (inst1 Dc x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hA : Γ ⊢[PRAAx] le one (inst1 A x))
    (hh : Γ ⊢[PRAAx] bounded h (inst1 A x) (inst1 E x))
    (hhalf : Γ ⊢[PRAAx] le (two*(inst1 Dc x*inst1 A x)) (inst1 E x))
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hEk : Γ ⊢[PRAAx] le one (inst1 Ek x))
    (hG : Γ ⊢[PRAAx] le
      (inst1 A x*(succ (count (inst1 q x))*inst1 Ee x)*inst1 Gd x+inst1 Gn x*(inst1 E x*inst1 Ek x))
      (inst1 E x*inst1 Ek x*inst1 Gd x))
    (fitn : Γ ⊢[PRAAx] le (Rn*inst1 Dc x+num 128)
      (RetainedTaylorDegreeBudget.innerNumerator (inst1 J x)*inst1 Dc x))
    (fitp : Γ ⊢[PRAAx] le (Rp*inst1 Dc x+num 8)
      (PrincipalRightUniformDerivative.innerNumerator (inst1 J x)*inst1 Dc x))
    (points : Γ ⊢[PRAAx] pointSchema c h Rn Rp Nm x)
    (start : Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c zero x))
      (inst1 a x) (inst1 D x))
    (roots : Γ ⊢[PRAAx] rootLogSchema charTableF charRootsF c
      (closedNum a D (transferNum (succ (count q)) A E Ee Ek Gn Gd) (transferDen E Ek Gd) Dc A E
        (pw (charCap q J) (succ (count q))))
      (closedDen D (transferDen E Ek Gd) E) (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) h (inst1 Ee x) (inst1 Ek x) (inst1 Gn x) (inst1 Gd x) Nm x) :
    Γ ⊢[PRAAx] lower
      (evaluate (characterTable (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x)) (inst2 c j x))
      (marginNum (inst1 a x) (inst1 D x)
        (inst1 A x*(succ (count (inst1 q x))*inst1 Ee x)*inst1 Gd x+
          inst1 Gn x*(inst1 E x*inst1 Ek x))
        (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 Dc x) (inst1 A x) (inst1 E x)
        (pw (charCap (inst1 q x) (inst1 J x)) (succ (count (inst1 q x)))) j)
      (marginDen (inst1 D x) (inst1 E x*inst1 Ek x*inst1 Gd x) (inst1 E x) j) := by
  have r := family_margin_propagation_roots charTableF charRootsF c (ordinals (succ (count q)))
    (charData q J k kp) (succ (count q)) a D Gn Gd Dc A E (charCap q J) Ee Ek h Nm x j hj
    (by rw [outer_at, data_at, size_at]; exact character_nonempty _ _ _ _)
    (by rw [outer_at, data_at, size_at]; exact character_degree _ _ _ _)
    hDc hE hA (by rw [cap_program]; exact cap_positive _ _) hh hhalf hD hGd hEk
    (by rw [size_at]; exact hG)
    (by rw [outer_at, data_at, size_at]; exact start)
    (by rw [outer_at, data_at, size_at, cap_program]
        exact character_mesh c _ _ _ _ h Rn Rp _ Nm x hq hDc fitn fitp points)
    roots
  rw [outer_at, data_at, size_at, cap_program] at r
  exact r

/-! ### Each factor, and the roots of its split -/

/-- **A margin of the product gives a margin of every table**:
`|S_χ(x)| ≥ a/(D·M^(count q))`, `M = charCap q J`. -/
theorem character_factor_lower (q J k kp x Dc a D o : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (succ (count q)))
    (hx : Γ ⊢[PRAAx] canonical x) (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D) :
    Γ ⊢[PRAAx] lower
      (evaluate (block charTableF (ordinals (succ (count q))) (charData q J k kp) o) x) a
      (D * pw (charCap q J) (count q)) :=
  lower_congr (.eqRefl _) (.eqRefl _)
    (congrMul (.eqRefl D) (congrAp2 powF (pred_succ (count q)) (.eqRefl _)))
    (family_factor_lower charTableF _ _ (succ (count q)) x one Dc (charCap q J) a D o ho
      (character_nonempty q J k kp) caps hx hDc (cap_positive q J) hD low)

/-- **The roots of the split of a nonprincipal table are away from a point where the product has
a margin.** -/
theorem character_apart_nonprincipal (q J k kp x Dc a D o e F : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : let T := entry (GeneratedExponentTables.block q) o
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (gap : Γ ⊢[PRAAx] lt
      ((num 8*(Dc*charCap q J)*e*unit (succ k)+F)*(D * pw (charCap q J) (count q)))
      (a*(unit (succ k)*F))) :
    Γ ⊢[PRAAx] factorsApart (ownRoots q o J k) x e F := by
  have ho' : Γ ⊢[PRAAx] lt o (succ (count q)) := lt_of_lt_of_le ho (le_succ_self _)
  have eb : Γ ⊢[PRAAx] block charTableF (ordinals (succ (count q))) (charData q J k kp) o ≐
      ownTable q o J k :=
    (char_block q J k kp o ho').eqTrans (char_table_nonprincipal q o J k kp ho)
  exact nonprincipal_apart q o J k x Dc (charCap q J) a (D * pw (charCap q J) (count q)) e F hq
    ho hs hx hxρ hDc hF (Common.one_le_mul _ _ hD (pw_one_le (cap_positive q J) _)) hhalf
    (centre_cap_congr _ _ _ _ _ eb (cap_at charTableF _ _ _ _ _ _ _ o caps ho'))
    (lower_congr (value_congr eb (.eqRefl x)) (.eqRefl _) (.eqRefl _)
      (character_factor_lower q J k kp x Dc a D o ho' hx hDc hD caps low)) gap

/-- **The roots of the split of the principal table are away from a point where the product has
a margin.** -/
theorem character_apart_principal (q J k kp x Dc a D e F : PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (gap : Γ ⊢[PRAAx] lt
      ((num 8*(Dc*charCap q J)*e*unit (succ kp)+F)*(D * pw (charCap q J) (count q)))
      (a*(unit (succ kp)*F))) :
    Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q J kp) x e F := by
  have ho' : Γ ⊢[PRAAx] lt (count q) (succ (count q)) := Order.lt_succ_of_le (le_refl _)
  have eb : Γ ⊢[PRAAx]
      block charTableF (ordinals (succ (count q))) (charData q J k kp) (count q) ≐
      PrincipalTaylorSplit.source q J (succ kp) :=
    (char_block q J k kp (count q) ho').eqTrans (char_table_principal q J k kp)
  exact principal_apart q J kp x Dc (charCap q J) a (D * pw (charCap q J) (count q)) e F hs hx
    hxρ hDc hF (Common.one_le_mul _ _ hD (pw_one_le (cap_positive q J) _)) hhalf
    (centre_cap_congr _ _ _ _ _ eb (cap_at charTableF _ _ _ _ _ _ _ (count q) caps ho'))
    (lower_congr (value_congr eb (.eqRefl x)) (.eqRefl _) (.eqRefl _)
      (character_factor_lower q J k kp x Dc a D (count q) ho' hx hDc hD caps low)) gap

#print axioms character_mesh
#print axioms character_margin_propagation
#print axioms character_margin_propagation_roots
#print axioms character_factor_lower
#print axioms character_apart_nonprincipal
#print axioms character_apart_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyCharacterMargin

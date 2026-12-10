import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin

/-!
# A margin of the product puts every factor close to the root sum of its split

The root form of the propagation (`MarginFamilyPropagation.rootLogSchema`) asks, at each mesh
point, that the logarithmic derivative of every table be close to the root sum of its list
(`MarginFamilyStep.closeBlocks`). For the root list of a split this is
`SplitLogDerivScheduled.budgeted_log_derivative`, which needs a margin `1/B` of the table, its
slope and `2B ≤ 2^p`. This module supplies those from a margin of the PRODUCT, one factor at a
time:

* `floor_of_margin`: `|v| ≥ a/D′` and `D′ ≤ a·B` give `|v| ≥ 1/B`;
* `family_factor_close`: for the family of `MarginFamilyTable` with the common cap `M` on
  `|w| ≤ 1/Dc` about a canonical `x`, `|x| ≤ ρ`, and the product margin `a/D`: if
  `D·M^(N−1) ≤ a·B` and `2B ≤ 2^p`, and the split of the factor `o` (degree `bound ≥ 1`, stage
  `t`) succeeds and pays its error at the precision `2^-p` on the radius `ρ + 1`, then

      `|S_o'(x)/S_o(x) − Σ_i 1/(x − R_i)| ≤ (2B + Dc·M·2B²)/2^p`

  (the slope `|S_o'(x)| ≤ Dc·M` is `MarginStepTaylor.table_slope`);
* `character_close_nonprincipal`, `character_close_principal`: the same for the scheduled tables
  of the characters modulo `q`, with `M = charCap q J`, `N − 1 = count q`, `ρ = anchor J`, and the
  precisions `2^-(k+1)`, `2^-(kp+1)` of the scheduled splits.

The numerator `2B + Dc·M·2B²` depends on the margin, the cap and `Dc` only.

Not proved here: these are statements about one factor. The statement for all factors at once
with one denominator (`closeBlocks`, the first half of `rootLogSchema`) is not assembled: the
nonprincipal and the principal splits have the precisions `2^-(k+1)` and `2^-(kp+1)`, and the
success tags of the nonprincipal splits would have to be given for all ordinals as a schema.
Explicit hypotheses: the success tags, `|x| ≤ ρ`, the caps, the product margin, `D·M^(N−1) ≤ a·B`
and `2B ≤ 2^p`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyClose

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length block)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianTaylorSplitCore (returnedRoots)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator)
open GeneratedExponentTables (count)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorCoefficientProgram (anchor)
open JoinNoGoOrder (lower_mono)
open PrincipalPoleChart (pole_table_degree)
open FarRightSums (ownTable ownRoots ordinals)
open MarginStepTaylor (table_slope)
open SplitLogDerivScheduled (budgeted_log_derivative nonprincipal_log_derivative
  principal_log_derivative)
open MarginFamilyTable (familyProduct nonemptyBlocks value_congr)
open MarginFamilyCap (capBlocks cap_at centre_cap_congr)
open MarginFamilyFactor (family_factor_lower)
open MarginFamilyCharacters (charTableF charData charCap char_block char_table_nonprincipal
  char_table_principal)
open MarginFamilyCharacterMargin (characterTable cap_positive character_factor_lower)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "deriv" => GaussianRationalHornerDerivative.evaluate

/-- `|v| ≥ a/D′` and `D′ ≤ a·B` give `|v| ≥ 1/B`. -/
theorem floor_of_margin (v a D' B : PTm n) (hD' : Γ ⊢[PRAAx] le one D')
    (hB : Γ ⊢[PRAAx] le one B) (low : Γ ⊢[PRAAx] lower v a D')
    (floor : Γ ⊢[PRAAx] le D' (a*B)) : Γ ⊢[PRAAx] lower v one B :=
  lower_mono v a D' one B hD' hB low (le_congr (one_mul _).eqSymm (.eqRefl _) floor)

/-- **A factor against the root sum of its split, from a margin of the product.** -/
theorem family_factor_close (inner : PR 2) (outer y N x Dc M a D o bound t ρ p B : PTm n)
    (ho : Γ ⊢[PRAAx] lt o N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer y N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer y N x one Dc M)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x ρ one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le one D)
    (hB : Γ ⊢[PRAAx] le one B)
    (hS : Γ ⊢[PRAAx] length (block inner outer y o) ≐ succ bound)
    (hd : Γ ⊢[PRAAx] le one bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (block inner outer y o) bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator (block inner outer y o) bound (succ ρ)*unit p)
      (one*errorDenominator (block inner outer y o) bound t))
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer y N) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw M (pred N)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (deriv (block inner outer y o) x) (evaluate (block inner outer y o) x))
      (rootSum (returnedRoots (block inner outer y o) bound t)
        (length (returnedRoots (block inner outer y o) bound t)) x)
      (two*B+(Dc*M)*(two*B*B)) (unit p) :=
  budgeted_log_derivative (block inner outer y o) bound t x ρ p B (Dc*M) hS hs budget hxρ hB
    (floor_of_margin _ a _ B (Common.one_le_mul _ _ hD (pw_one_le hM _)) hB
      (family_factor_lower inner outer y N x one Dc M a D o ho ne caps hx hDc hM hD low) floor)
    (table_slope (block inner outer y o) bound x Dc M hS hd hDc
      (cap_at inner outer y N x one Dc M o caps ho)) small

/-- **A nonprincipal table against the root sum of its split, from a margin of the product of
the tables of all characters.** -/
theorem character_close_nonprincipal (q J k kp x Dc a D B o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hs : let T := entry (GeneratedExponentTables.block q) o
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q J) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k))) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (deriv (ownTable q o J k) x) (evaluate (ownTable q o J k) x))
      (rootSum (ownRoots q o J k) (length (ownRoots q o J k)) x)
      (two*B+(Dc*charCap q J)*(two*B*B)) (unit (succ k)) := by
  have ho' : Γ ⊢[PRAAx] lt o (succ (count q)) := lt_of_lt_of_le ho (le_succ_self _)
  have eb : Γ ⊢[PRAAx] block charTableF (ordinals (succ (count q))) (charData q J k kp) o ≐
      ownTable q o J k :=
    (char_block q J k kp o ho').eqTrans (char_table_nonprincipal q o J k kp ho)
  have cap := centre_cap_congr x one Dc (charCap q J) one eb
    (cap_at charTableF _ _ _ _ _ _ _ o caps ho')
  exact nonprincipal_log_derivative q o J k x B (Dc*charCap q J) hq ho hs hxρ hB
    (floor_of_margin _ a _ B (Common.one_le_mul _ _ hD (pw_one_le (cap_positive q J) _)) hB
      (lower_congr (value_congr eb (.eqRefl x)) (.eqRefl _) (.eqRefl _)
        (character_factor_lower q J k kp x Dc a D o ho' hx hDc hD caps low)) floor)
    (table_slope (ownTable q o J k) (horizon q J (succ k)) x Dc (charCap q J)
      (NonprincipalExponentTaylorSplit.source_length _ _ _ _ _) (pole_table_degree q J (succ k))
      hDc cap) small

/-- **The principal table against the root sum of its split, from a margin of the product of the
tables of all characters.** -/
theorem character_close_principal (q J k kp x Dc a D B : PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x (anchor J) one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) x one Dc (charCap q J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (floor : Γ ⊢[PRAAx] le (D * pw (charCap q J) (count q)) (a*B))
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ kp))) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (deriv (PrincipalTaylorSplit.source q J (succ kp)) x)
        (evaluate (PrincipalTaylorSplit.source q J (succ kp)) x))
      (rootSum (PrincipalTaylorSplit.roots q J kp) (length (PrincipalTaylorSplit.roots q J kp)) x)
      (two*B+(Dc*charCap q J)*(two*B*B)) (unit (succ kp)) := by
  have ho' : Γ ⊢[PRAAx] lt (count q) (succ (count q)) := Order.lt_succ_of_le (le_refl _)
  have eb : Γ ⊢[PRAAx]
      block charTableF (ordinals (succ (count q))) (charData q J k kp) (count q) ≐
      PrincipalTaylorSplit.source q J (succ kp) :=
    (char_block q J k kp (count q) ho').eqTrans (char_table_principal q J k kp)
  have cap := centre_cap_congr x one Dc (charCap q J) one eb
    (cap_at charTableF _ _ _ _ _ _ _ (count q) caps ho')
  exact principal_log_derivative q J kp x B (Dc*charCap q J) hs hxρ hB
    (floor_of_margin _ a _ B (Common.one_le_mul _ _ hD (pw_one_le (cap_positive q J) _)) hB
      (lower_congr (value_congr eb (.eqRefl x)) (.eqRefl _) (.eqRefl _)
        (character_factor_lower q J k kp x Dc a D (count q) ho' hx hDc hD caps low)) floor)
    (table_slope (PrincipalTaylorSplit.source q J (succ kp)) (horizon q J (succ kp)) x Dc
      (charCap q J) (PrincipalTaylorSplit.source_length _ _ _) (pole_table_degree q J (succ kp))
      hDc cap) small

#print axioms family_factor_close
#print axioms character_close_nonprincipal
#print axioms character_close_principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyClose

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepApart

/-!
# A margin of the product keeps the roots of every factor's split away

For the family `S_o = block inner outer y o`, `o < N`, of `MarginFamilyTable` with the common cap
`|S_o(x + w)| ≤ M` on `|w| ≤ 1/Dc` about a canonical point `x`, a margin `|P_N(x)| ≥ a/D` of the
product table gives the margin `a/(D·M^(N−1))` of every factor
(`MarginFamilyFactor.family_factor_lower`), and a margin of a table keeps the roots of its split
away (`MarginStepApart.apart_of_margin`). Composed:

* `family_apart`: for `o < N`, if the split of `S_o` (degree bound `bound`, stage `t`) succeeds and
  pays its coefficient error at the precision `2^-p` on the disk of radius `ρ + 1`, and `|x| ≤ ρ`,
  then every root of that split is at distance at least `e/F` from `x`
  (`TubeMarksNodes.factorsApart`), provided `2·Dc·e ≤ F` and

      `(8·Dc·M·e·2^p + F)·D·M^(N−1) < a·2^p·F`.

* `gap_of_room`: the inequality holds for `e/F = a/(32·Dc·M·D′)` with `D′ = D·M^(N−1)` as soon as
  `2·D′ ≤ a·2^p`: so the distance `e/F` depends on the margin `a/D`, the cap `M`, the radius `1/Dc`
  and the number `N` of factors only, and not on the stage of a table, its degree or the length of
  its root list, once the split error `2^-p` is at most half the margin of the factor.

Not proved here (explicit hypotheses): `nonemptyBlocks`, the caps, `canonical x`, `|x| ≤ ρ`, the
margin of the product, the success tag and the error budget of the split of the factor `o`, its
length, `2·Dc·e ≤ F` and the gap inequality (resp. `2·D′ ≤ a·2^p` in `gap_of_room`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length block)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower)
open GaussianTaylorSplitCore (returnedRoots)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator)
open TubeMarksNodes (factorsApart)
open MarginStepApart (apart_of_margin)
open MarginFamilyTable (familyProduct nonemptyBlocks)
open MarginFamilyCap (capBlocks cap_at)
open MarginFamilyFactor (family_factor_lower)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- **The roots of the split of every factor are away from a point where the product has a
margin.** -/
theorem family_apart (inner : PR 2) (outer y N x Dc M a D o bound t ρ p e F : PTm n)
    (ho : Γ ⊢[PRAAx] lt o N) (ne : Γ ⊢[PRAAx] nonemptyBlocks inner outer y N)
    (caps : Γ ⊢[PRAAx] capBlocks inner outer y N x one Dc M)
    (hx : Γ ⊢[PRAAx] canonical x) (hxρ : Γ ⊢[PRAAx] bounded x ρ one)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hM : Γ ⊢[PRAAx] le one M) (hD : Γ ⊢[PRAAx] le one D)
    (hF : Γ ⊢[PRAAx] le one F)
    (hS : Γ ⊢[PRAAx] length (block inner outer y o) ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status (block inner outer y o) bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator (block inner outer y o) bound (succ ρ)*unit p)
      (one*errorDenominator (block inner outer y o) bound t))
    (hhalf : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (low : Γ ⊢[PRAAx] lower (evaluate (familyProduct inner outer y N) x) a D)
    (gap : Γ ⊢[PRAAx] lt ((num 8*(Dc*M)*e*unit p+F)*(D*pw M (pred N))) (a*(unit p*F))) :
    Γ ⊢[PRAAx] factorsApart (returnedRoots (block inner outer y o) bound t) x e F :=
  apart_of_margin (block inner outer y o) bound t x ρ p Dc M a (D*pw M (pred N)) e F hS hs budget
    hx hxρ hDc hF (Common.one_le_mul _ _ hD (pw_one_le hM _)) hhalf
    (cap_at inner outer y N x one Dc M o caps ho)
    (family_factor_lower inner outer y N x one Dc M a D o ho ne caps hx hDc hM hD low) gap

/-- **An admissible distance**: with `2·D′ ≤ a·U` (`U = 2^p` the precision of the split, `a/D′`
the margin of the factor) the gap inequality of `apart_of_margin` holds for
`e/F = a/(32·Dc·M·D′)`. -/
theorem gap_of_room (Dc M U a D' : PTm n) (hDc : Γ ⊢[PRAAx] le one Dc)
    (hM : Γ ⊢[PRAAx] le one M) (hD' : Γ ⊢[PRAAx] le one D')
    (room : Γ ⊢[PRAAx] le (two*D') (a*U)) :
    Γ ⊢[PRAAx] lt ((num 8*(Dc*M)*a*U+num 32*(Dc*M)*D')*D') (a*(U*(num 32*(Dc*M)*D'))) := by
  have hDM : Γ ⊢[PRAAx] le one (Dc*M) := Common.one_le_mul _ _ hDc hM
  have hDD : Γ ⊢[PRAAx] le one (D'*D') := Common.one_le_mul _ _ hD' hD'
  have hP : Γ ⊢[PRAAx] le one ((Dc*M)*(D'*D')) := Common.one_le_mul _ _ hDM hDD
  have s1 : Γ ⊢[PRAAx] le ((Dc*M*D')*(two*D')) ((Dc*M*D')*(a*U)) :=
    Common.mul_le_mul (le_refl _) room
  show Γ ⊢[PRAAx] le (succ ((num 8*(Dc*M)*a*U+num 32*(Dc*M)*D')*D'))
    (a*(U*(num 32*(Dc*M)*D')))
  ipra_le 24 * sl s1 + 16 * sl hP + sl (zero_le (num 15 : PTm n))

#print axioms family_apart
#print axioms gap_of_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MarginFamilyApart

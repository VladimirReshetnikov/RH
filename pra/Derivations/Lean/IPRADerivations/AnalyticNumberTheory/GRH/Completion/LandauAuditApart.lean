import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalSchemaApart

/-!
# The untwisted list of the model is away from a point NEAR a point with a margin

Audit of the "two-mesh" proposal of the external report
`pra/docs/reports/external_research_2026-12-10/finite_landau`: the margins are propagated on an
outer mesh of denominator `S`, the continuation path has its centres on a finer mesh. A centre `y`
of the finer mesh that is not a point of the outer mesh has no margin in the antecedent
`allBelow` of `twoSidedSchema`; it lies within `1/S` of an outer point `x` that has one.

`FinePositionApart.fine_between_margin` transfers the margin with the loss of a factor two, and
`VerticalSchemaApart.model_list_apart` reads the separation from the margin at `y`. Composed, with
`M = charCap q J`:

* `between_list_apart`: **if `|P(x)| ≥ a/D`, `|y − x| ≤ e/F`, `32·e ≤ F`,
  `2·8·16·M^(count q + 1)·e·D ≤ a·F`, then every entry of the untwisted list of the model is at
  distance at least `1/(32·16·M·(2·D)·M^(count q))` from `y`**: half of the separation at `x`.

Against `model_list_apart` at the point `x` the stage conditions are doubled:
`2·((2·D)·M^(count q)) ≤ 2^(k+1)` and `≤ 2^(kp+1)`, i.e. `4·D·M^(count q) ≤ Ek` in place of the
`2·D·M^(count q) ≤ Ek` that `VerticalSchemaApart.mesh_point_apart` derives from `hBfloor` and
`small`. A budget `B ≥ 2·D·M^(count q)` with `2·B ≤ Ek` pays it.

Not proved here (named hypotheses): the positions of `x` and of `y` (both canonical, both in the
disk `|·| ≤ anchor J − 7/16`), the margin at `x`, the distance, the two room inequalities and the
stage conditions. Nothing is said about the twisted list, the barrier point or `r0`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LandauAuditApart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open QuarticTaylorCoefficientProgram (anchor)
open TubeMarksNodes (factorsApart)
open FarRightSums (untwistedRoots)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable)
open FinePositionApart (fine_between_margin)
open VerticalSchemaApart (model_list_apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The untwisted list of the model at a point near a point with a margin**: distance at least
`1/(32·16·M·(2·D)·M^(count q))` from `y` if `|P(x)| ≥ a/D` and `|y − x| ≤ e/F` with the Lipschitz
loss at most half of the margin. -/
theorem between_list_apart (q J k kp x y a D e F : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hxb : Γ ⊢[PRAAx] bounded x (monus (num 16*anchor J) (num 7)) (num 16))
    (hy : Γ ⊢[PRAAx] canonical y)
    (hyb : Γ ⊢[PRAAx] bounded y (monus (num 16*anchor J) (num 7)) (num 16))
    (ha : Γ ⊢[PRAAx] le one a) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded y x e F) (hhalf : Γ ⊢[PRAAx] le (two*(num 16*e)) F)
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) x) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 16*pw (charCap q J) (succ (count q)))*e*D)) (a*F))
    (roomk : Γ ⊢[PRAAx] le (two*((two*D) * pw (charCap q J) (count q))) (unit (succ k)))
    (roomp : Γ ⊢[PRAAx] le (two*((two*D) * pw (charCap q J) (count q))) (unit (succ kp))) :
    Γ ⊢[PRAAx] factorsApart (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) y
      one (num 32*(num 16*charCap q J)*((two*D) * pw (charCap q J) (count q))) :=
  model_list_apart q J k kp y a (two*D) hq hk hsp hy hyb ha (by ipra_pos)
    (fine_between_margin q J k kp x y a D e F hq hx hxb hy he hF hD near hhalf low room)
    roomk roomp

#print axioms between_list_apart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LandauAuditApart

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentApart

/-!
# Every table and every root at the mesh points of the real segment, and between them

`RealSegmentCut.real_segment_margin` gives a margin `|P(c(j, x))| ≥ a/D` of the product table
`P = characterTable q J k kp` at every point `c(j, x) = meshPoint J S a₀ (j, x)`, `j ≤ Nm`, of the
mesh on the real axis (`RealSegmentMesh`; there `D` is `D₀·2·2^jj`, resp. `D₀·2·4^(G₀+1)`). This
module states what such a margin gives at a mesh point, by `RealSegmentApart` and the position of
the mesh points (`RealSegmentMesh.mesh_position`). Write `M = charCap q J`,
`D′ = D·M^(count q)`.

* `mesh_factor_nonprincipal`, `mesh_factor_principal`: every table has the margin `a/D′` at
  `c(j, x)`;
* `mesh_apart_nonprincipal`, `mesh_apart_principal`: every root of the split of every table is at
  distance at least `1/(32·8·M·D′)` from `c(j, x)`, if `2·D′ ≤ 2^(k+1)` (resp. `2^(kp+1)`),
  `550 ≤ k`, and the principal split succeeds;
* `mesh_between`: for a canonical point `y` with `|y − c(j, x)| ≤ e/F`, `16·e ≤ F`,
  `2·8·8·M^(count q + 1)·e·D ≤ a·F`: `|P(y)| ≥ a/(2·D)`. For the points of the real segment
  within half a step of a mesh point (`e/F = 1/(2S)`) the two conditions read `8 ≤ S` and
  `64·M^(count q + 1)·D ≤ a·S`. If `y` is itself a real vertex with real part in `[1/2, 4]`
  (`RealSegmentVertex.real_vertex_bound`), the statements of `RealSegmentApart` apply at `y` with
  `2·D` in place of `D`: every table has the margin `a/(2·D′)` and every root of every split is
  at distance at least `1/(32·8·M·2·D′)` from `y`.

`q`, `k`, `kp`, `a`, `D` are terms here (the values of the programs at the datum).

Not proved here (explicit hypotheses): the margin of the product at the mesh point (`low`); the
conditions on the mesh (`1 ≤ S`, `S + 2·Nm ≤ 2·a₀`, `a₀ ≤ 4·S`); `q = succ (pred q)`, `1 ≤ a`,
`1 ≤ D`; the stage conditions and the success tag of the principal split; in `mesh_between` the
point `y`, its distance from the mesh point and the two inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentPoints

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalLowerBounds (lower)
open GeneratedExponentTables (count)
open TubeMarksNodes (factorsApart)
open FarRightSums (ownTable ownRoots)
open MarginFamilyCharacters (charCap)
open MarginFamilyCharacterMargin (characterTable)
open RealSegmentMesh (meshPoint mesh_position)
open RealSegmentApart (point_factor_nonprincipal point_factor_principal point_apart_nonprincipal
  point_apart_principal between_margin)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **The margin of a nonprincipal table at a mesh point.** -/
theorem mesh_factor_nonprincipal (J S a0 : PTm 1) (q k kp a D Nm x j o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hj : Γ ⊢[PRAAx] le j Nm)
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k kp) (inst2 (meshPoint J S a0) j x)) a D) :
    Γ ⊢[PRAAx] lower (evaluate (ownTable q o (inst1 J x) k) (inst2 (meshPoint J S a0) j x)) a
      (D * pw (charCap q (inst1 J x)) (count q)) :=
  have pos := mesh_position J S a0 Nm j x hS cut hr hj
  point_factor_nonprincipal q (inst1 J x) k kp _ a D o hq ho pos.andE₁ pos.andE₂ hD low

/-- **The margin of the principal table at a mesh point.** -/
theorem mesh_factor_principal (J S a0 : PTm 1) (q k kp a D Nm x j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hj : Γ ⊢[PRAAx] le j Nm)
    (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k kp) (inst2 (meshPoint J S a0) j x)) a D) :
    Γ ⊢[PRAAx] lower
      (evaluate (PrincipalTaylorSplit.source q (inst1 J x) (succ kp))
        (inst2 (meshPoint J S a0) j x)) a (D * pw (charCap q (inst1 J x)) (count q)) :=
  have pos := mesh_position J S a0 Nm j x hS cut hr hj
  point_factor_principal q (inst1 J x) k kp _ a D hq pos.andE₁ pos.andE₂ hD low

/-- **The roots of the split of a nonprincipal table are away from every mesh point.** -/
theorem mesh_apart_nonprincipal (J S a0 : PTm 1) (q k kp a D Nm x j o : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hj : Γ ⊢[PRAAx] le j Nm)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k kp) (inst2 (meshPoint J S a0) j x)) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q (inst1 J x)) (count q))) (unit (succ k))) :
    Γ ⊢[PRAAx] factorsApart (ownRoots q o (inst1 J x) k) (inst2 (meshPoint J S a0) j x) one
      (num 32*(num 8*charCap q (inst1 J x))*(D * pw (charCap q (inst1 J x)) (count q))) :=
  have pos := mesh_position J S a0 Nm j x hS cut hr hj
  point_apart_nonprincipal q (inst1 J x) k kp _ a D o hq ho hk pos.andE₁ pos.andE₂ ha hD low room

/-- **The roots of the split of the principal table are away from every mesh point.** -/
theorem mesh_apart_principal (J S a0 : PTm 1) (q k kp a D Nm x j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q (inst1 J x) kp ≐ one)
    (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hj : Γ ⊢[PRAAx] le j Nm)
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D)
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k kp) (inst2 (meshPoint J S a0) j x)) a D)
    (room : Γ ⊢[PRAAx] le (two*(D * pw (charCap q (inst1 J x)) (count q))) (unit (succ kp))) :
    Γ ⊢[PRAAx] factorsApart (PrincipalTaylorSplit.roots q (inst1 J x) kp)
      (inst2 (meshPoint J S a0) j x) one
      (num 32*(num 8*charCap q (inst1 J x))*(D * pw (charCap q (inst1 J x)) (count q))) :=
  have pos := mesh_position J S a0 Nm j x hS cut hr hj
  point_apart_principal q (inst1 J x) k kp _ a D hq hsp pos.andE₁ pos.andE₂ ha hD low room

/-- **The margin of the product between two mesh points.** -/
theorem mesh_between (J S a0 : PTm 1) (q k kp a D Nm x j y e F : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hS : Γ ⊢[PRAAx] le one (inst1 S x))
    (cut : Γ ⊢[PRAAx] le (inst1 S x+two*Nm) (two*inst1 a0 x))
    (hr : Γ ⊢[PRAAx] le (inst1 a0 x) (num 4*inst1 S x)) (hj : Γ ⊢[PRAAx] le j Nm)
    (hy : Γ ⊢[PRAAx] canonical y) (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hD : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded y (inst2 (meshPoint J S a0) j x) e F)
    (hhalf : Γ ⊢[PRAAx] le (two*(num 8*e)) F)
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable q (inst1 J x) k kp) (inst2 (meshPoint J S a0) j x)) a D)
    (room : Γ ⊢[PRAAx] le
      (two*(num 8*(num 8*pw (charCap q (inst1 J x)) (succ (count q)))*e*D)) (a*F)) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q (inst1 J x) k kp) y) a (two*D) :=
  have pos := mesh_position J S a0 Nm j x hS cut hr hj
  between_margin q (inst1 J x) k kp _ y a D e F hq pos.andE₁ pos.andE₂ hy he hF hD near hhalf low
    room

#print axioms mesh_factor_nonprincipal
#print axioms mesh_factor_principal
#print axioms mesh_apart_nonprincipal
#print axioms mesh_apart_principal
#print axioms mesh_between

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSegmentPoints

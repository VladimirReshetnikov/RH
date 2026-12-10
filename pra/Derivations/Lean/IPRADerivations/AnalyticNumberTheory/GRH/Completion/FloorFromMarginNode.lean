import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FloorFromMarginFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLevelTowerLarge

/-!
# A failed source floor at the modulus one against a margin of the character tables modulo 18480

Notation. `Q = towerLevel = 1·2·3·5·7·11·8` (the numeral 18480), `J L S H j u` arbitrary terms, the
node `z = chartPoint (vertexCenter J S H j) u`, `k_q = prescribedStage q J L`,
`reportSplitStage q J L = k_q − 1`, and

    `T = PrincipalTaylorSplit.source Q J (reportSplitStage Q J L + 1)`,

the stored principal table of the level `Q`. `RHLevelTowerLarge.failed_floor_small` derives, from a
failed source floor `|P_1(z)| < 3/2^(μ_1+2)` at the modulus one at a node with `1/2 ≤ Re s ≤ 1`,

    `|T(z)| ≤ 4779·C/2^(k_1)`,     `C = costCap Q J = 2^56·(32·size Q J)^4`.

`P = characterTable Q J k (reportSplitStage Q J L)` is the product of the `count Q + 1` scheduled
tables of the characters modulo `Q`; the nonprincipal stage `k` is arbitrary. `M = charCap Q J`
and `D′ = D·M^(count Q)`.

## The identification

The table `T` of the small value IS the factor of `P` at the principal ordinal `count Q`: with
the stage `kp = reportSplitStage Q J L` of the principal table,
`MarginFamilyCharacters.char_table_principal` gives the factor
`PrincipalTaylorSplit.source Q J (kp + 1)`, the same term as `T`
(`FloorFromMarginFactor.principal_block`). The level is the term `towerLevel`
(`tower_numeral`: it is the numeral 18480; `character_table_congr`: the product table depends on
the level only up to derivable equality; `tower_modulus`: `Q = succ (pred Q)`, the hypothesis `hq`
of the margin theorems). `J` is the same free term in both statements.

## Results

* `small_of_guards`: the small value `|T(z)| ≤ 4779·C/2^(k_1)` from an eligible node
  (`PrincipalSourceFloorNode.Eligible`), the eight formulas of the remaining region and the failed
  floor.
* `node_margin_absurd` (**the join at a node**): the failed floor at the node `z` and a margin
  `|P(x)| ≥ a/D` at a point `x ≐ z` derive every formula when

      `4779·C·D·M^(count Q) < a·2^(k_1)`.

* `node_margin_absurd_near` (**a node near a mesh point**): the same from a margin `|P(x)| ≥ a/D`
  at a canonical point `x` with `|z − x| ≤ e/F`, `2·Dc·e ≤ F`, when

      `(8·Dc·M·e·2^(k_1) + 4779·C·F)·D·M^(count Q) < a·F·2^(k_1)`.

* `node_margin_absurd_close` (**another stage or another point**): the same from a margin of
  `characterTable Q J k kp` at `x`, for an ARBITRARY stage `kp`, and a closeness bound
  `|source Q J (kp+1) (x) − T(z)| ≤ e/F`, when
  `(e·2^(k_1) + 4779·C·F)·D·M^(count Q) < a·F·2^(k_1)`.
* `size_of_room`: the size inequality of `node_margin_absurd` from the existing budget
  `RHLevelTowerBudget.master`: if `5τ + 1753 ≤ 56·majorantBits 1 J` and

      `2·D′ ≤ a·E₀(Q)·2^(5τ)`       (`E₀(Q) = denominator Q J (H+4) (rate Q J) + 12·Q`),

  then `4779·C·D′ < a·2^(k_1)`. So the budget of the tower pays a factor margin
  `a/D′ ≥ 2/(E₀(Q)·2^(5τ))`, `5τ ≤ 56·B − 1753`, `B = majorantBits 1 J`, and no smaller one.

Not proved here (explicit hypotheses): the margin of the product (`low`); the caps of all tables
about the point (`caps`); the node facts of `failed_floor_small` (`8 ≤ L`, `1 ≤ S`, `H ≤ J + 8`,
`j ≤ 2HS`, `|u| ≤ 1`, `1/2 ≤ Re s ≤ 1`) and the failed floor; the identification of the point
(`ex : x ≐ z`, resp. the distance `near`, resp. the closeness `close`); and the SIZE inequality.
The size inequality is not derived from the existing parameters, and it does not hold for them
in the standard model (a reading of the terms, not a derivation): `k_1 = B·(13 + 11·g) + 4` with
`B = majorantBits 1 J` and `g = binaryLength (128·L)` (`prescribed_stage_eq`), while
`M = charCap Q J ≥ 5·(8·anchor J − 2) > 2^B` and the margins of `RealSegmentCut` have
`a/D ≤ 2/((8·denominator Q)^(count Q)·8Q)` already at the start (`mesh_start_margin`), so
`D′/a ≥ M^(count Q) > 2^(B·count Q)`. The inequality therefore needs `13 + 11·g > count Q`, where
`count Q` is the number of nonprincipal characters modulo 18480 (`φ(18480) − 1 = 3839`), that is
`g ≥ 348`; at the report length `L = reportLT N` of a cutoff `N = 100` one has `g = 10`
(`k_1 = 123·B + 4`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginNode

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalOrdinateBand (rate)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical evaluate qadd_canonical)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GeneratedExponentTables (count)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalSourceFloorNode (Eligible)
open PrincipalTaylorPrescribedBudget (majorantBits prescribedStage)
open PrincipalTaylorSplit (source)
open QuarticTaylorCoefficientProgram (anchor)
open FarRightSums (ordinals)
open MarginFamilyTable (value_congr)
open MarginFamilyCap (capBlocks)
open MarginFamilyCharacters (charTableF charData charCap)
open MarginFamilyCharacterMargin (characterTable)
open RHSourceFloorRegion (failedFloorAt remainingGuards half_of_active real_lt_of_strip)
open RHLevelTowerBudget (costCap cost_cap_positive master)
open RHLevelTowerChain (towerLevel tower_level_eq tower_positive tower_cap)
open RHLevelTowerLarge (failed_floor_small)
open FloorFromMarginFactor (margin_small_absurd margin_small_absurd_near margin_small_absurd_point
  factor_denominator_positive)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ### The level -/

/-- The level is the numeral `18480`. -/
theorem tower_numeral : Γ ⊢[PRAAx] (towerLevel : PTm n) ≐ num 18480 := tower_level_eq

/-- The level is a successor: the hypothesis `q = succ (pred q)` of the margin theorems. -/
theorem tower_modulus : Γ ⊢[PRAAx] (towerLevel : PTm n) ≐ succ (pred towerLevel) :=
  Common.pos_of_one_le tower_positive

/-- The product table of the characters depends on its four arguments up to derivable equality. -/
theorem character_table_congr {q q' J J' k k' kp kp' : PTm n} (hq : Γ ⊢[PRAAx] q ≐ q')
    (hJ : Γ ⊢[PRAAx] J ≐ J') (hk : Γ ⊢[PRAAx] k ≐ k') (hkp : Γ ⊢[PRAAx] kp ≐ kp') :
    Γ ⊢[PRAAx] characterTable q J k kp ≐ characterTable q' J' k' kp' := by
  have hc : Γ ⊢[PRAAx] count q ≐ count q' := by
    ipra_congr (count (var 0) : PTm 1) with [hq]
  have ho : Γ ⊢[PRAAx] ordinals (succ (count q)) ≐ ordinals (succ (count q')) := by
    ipra_congr (ordinals (var 0) : PTm 1) with [congrSucc hc]
  have hd : Γ ⊢[PRAAx] charData q J k kp ≐ charData q' J' k' kp' := by
    ipra_congr (charData (var 0) (var 1) (var 2) (var 3) : PTm 4) with [hq, hJ, hk, hkp]
  exact congrAp3 (MarginFamilyTable.familyF charTableF) (congrSucc hc) ho hd

/-- The product table of the numeral `18480` is the product table of the level. -/
theorem tower_table_numeral (J k kp : PTm n) :
    Γ ⊢[PRAAx] characterTable (num 18480) J k kp ≐ characterTable towerLevel J k kp :=
  character_table_congr tower_numeral.eqSymm (.eqRefl J) (.eqRefl k) (.eqRefl kp)

/-! ### The size inequality from the budget of the tower -/

/-- `4779·C·D′ < a·W` from `4096·C·E·G ≤ W`, `2·D′ ≤ a·E·G` and `C·D′ ≥ 1`. -/
theorem size_arith (C E G W a D' : PTm n)
    (h : Γ ⊢[PRAAx] le (num 4096*((C*E)*G)) W)
    (hfit : Γ ⊢[PRAAx] le (two*D') (a*(E*G)))
    (hCD : Γ ⊢[PRAAx] le one (C*D')) :
    Γ ⊢[PRAAx] lt ((num 4779*C)*D') (a*W) := by
  change Γ ⊢[PRAAx] le (succ ((num 4779*C)*D')) (a*W)
  ipra_le 𝔞 a * sl h + 4096 * 𝔞 C * sl hfit + 3413 * sl hCD + 3412

/-- **The size inequality from the budget of the tower.** If `5τ + 1753 ≤ 56·majorantBits 1 J`
and the denominator `D′` of the margin of the factor satisfies `2·D′ ≤ a·E₀(Q)·2^(5τ)`, then
`4779·costCap Q J·D′ < a·2^(k_1)`. -/
theorem size_of_room (J L H τ a D' : PTm n) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hroom : Γ ⊢[PRAAx] le (num 5*τ+num 1753) (num 56*majorantBits one J))
    (hD' : Γ ⊢[PRAAx] le one D')
    (hfit : Γ ⊢[PRAAx] le (two*D')
      (a*((denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel)*
        unit (num 5*τ)))) :
    Γ ⊢[PRAAx] lt ((num 4779*costCap towerLevel J)*D') (a*unit (prescribedStage one J L)) :=
  size_arith (costCap towerLevel J)
    (denominator towerLevel J (H+num 4) (rate towerLevel J)+num 12*towerLevel) (unit (num 5*τ))
    (unit (prescribedStage one J L)) a D'
    (le_congr (congrMul (pw_numeral 2 12) (.eqRefl _)) (.eqRefl _)
      (master towerLevel J L H τ tower_positive tower_cap hL hH hroom))
    hfit
    (Common.one_le_mul _ _ (cost_cap_positive towerLevel J tower_positive) hD')

section Node

variable (J L S H j u : PTm n)

/-! ### The small value at a node of the remaining region -/

/-- `1/2 ≤ Re s` at a node of the remaining region. -/
theorem guards_half (hL : Γ ⊢[PRAAx] le (num 8) L)
    (guards : ∀ φ ∈ remainingGuards one J L S H j u, Γ ⊢[PRAAx] φ) :
    Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)) :=
  half_of_active L _ _ (le_trans (Common.one_le_succ (num 7)) hL) (guards _ (List.Mem.head _))

/-- `Re s ≤ 1` at a node of the remaining region. -/
theorem guards_left (guards : ∀ φ ∈ remainingGuards one J L S H j u, Γ ⊢[PRAAx] φ) :
    Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)) :=
  le_of_lt (real_lt_of_strip _ _ _ (guards _ (List.Mem.tail _ (List.Mem.head _))))

/-- **The small value of the principal table of the level 18480 at an eligible node of the
remaining region where the floor of the modulus one fails.** -/
theorem small_of_guards (i : PTm n) (e : Eligible Γ one J L S H i j u)
    (guards : ∀ φ ∈ remainingGuards one J L S H j u, Γ ⊢[PRAAx] φ)
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j u) :
    Γ ⊢[PRAAx] bounded (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
      (chartPoint (vertexCenter J S H j) u))
      (num 4779*costCap towerLevel J) (unit (prescribedStage one J L)) :=
  failed_floor_small J L S H j u e.hL e.hS e.hH e.hj e.hu (guards_half J L S H j u e.hL guards)
    (guards_left J L S H j u guards) failed

/-! ### The join at a node -/

/-- **The join at a node.** A failed source floor of the modulus one at the node `z` and a margin
`|P(x)| ≥ a/D` of the product of the character tables modulo 18480 at a point `x ≐ z` derive
every formula when `4779·costCap Q J·D·M^(count Q) < a·2^(k_1)`. -/
theorem node_margin_absurd (k Dc a D x : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j u)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D)
    (ex : Γ ⊢[PRAAx] x ≐ chartPoint (vertexCenter J S H j) u)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J k (reportSplitStage towerLevel J L)) (succ (count towerLevel))
      (chartPoint (vertexCenter J S H j) u) one Dc (charCap towerLevel J))
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel J k (reportSplitStage towerLevel J L)) x) a D)
    (size : Γ ⊢[PRAAx] lt
      ((num 4779*costCap towerLevel J)*(D * pw (charCap towerLevel J) (count towerLevel)))
      (a*unit (prescribedStage one J L))) :
    Γ ⊢[PRAAx] φ :=
  margin_small_absurd towerLevel J k (reportSplitStage towerLevel J L)
    (chartPoint (vertexCenter J S H j) u) Dc a D (num 4779*costCap towerLevel J)
    (unit (prescribedStage one J L)) φ (qadd_canonical _ _) hDc hD (unit_positive _) caps
    (lower_congr (value_congr (.eqRefl _) ex) (.eqRefl _) (.eqRefl _) low)
    (failed_floor_small J L S H j u hL hS hH hj hu hhalf hab failed) size

/-- **The join at a node near a point with a margin.** A failed source floor of the modulus one
at the node `z` and a margin `|P(x)| ≥ a/D` at a canonical point `x` with `|z − x| ≤ e/F`,
`2·Dc·e ≤ F`, derive every formula when
`(8·Dc·M·e·2^(k_1) + 4779·costCap Q J·F)·D·M^(count Q) < a·F·2^(k_1)`. -/
theorem node_margin_absurd_near (k Dc a D x e F : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j u)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (near : Γ ⊢[PRAAx] distanceBounded (chartPoint (vertexCenter J S H j) u) x e F)
    (hstep : Γ ⊢[PRAAx] le (two*(Dc*e)) F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J k (reportSplitStage towerLevel J L)) (succ (count towerLevel))
      x one Dc (charCap towerLevel J))
    (low : Γ ⊢[PRAAx] lower
      (evaluate (characterTable towerLevel J k (reportSplitStage towerLevel J L)) x) a D)
    (size : Γ ⊢[PRAAx] lt
      (((num 8*(Dc*charCap towerLevel J)*e)*unit (prescribedStage one J L)+
          (num 4779*costCap towerLevel J)*F)*
        (D * pw (charCap towerLevel J) (count towerLevel)))
      (a*(F*unit (prescribedStage one J L)))) :
    Γ ⊢[PRAAx] φ :=
  margin_small_absurd_point towerLevel J k (reportSplitStage towerLevel J L) x
    (chartPoint (vertexCenter J S H j) u) Dc a D (num 4779*costCap towerLevel J)
    (unit (prescribedStage one J L)) e F φ hx (qadd_canonical _ _) hDc hD (unit_positive _) hF
    near hstep caps low (failed_floor_small J L S H j u hL hS hH hj hu hhalf hab failed) size

/-- **The join against a table of another stage, or at another point.** A failed source floor of
the modulus one at the node `z` and a margin `|P(x)| ≥ a/D` of `P = characterTable Q J k kp`, for
an arbitrary stage `kp` of the principal table and a canonical point `x`, derive every formula if
`|source Q J (kp+1) (x) − T(z)| ≤ e/F` and
`(e·2^(k_1) + 4779·costCap Q J·F)·D·M^(count Q) < a·F·2^(k_1)`. -/
theorem node_margin_absurd_close (k kp Dc a D x e F : PTm n) (φ : Fm PTm n)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hS : Γ ⊢[PRAAx] le one S)
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hj : Γ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hhalf : Γ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Γ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (failed : Γ ⊢[PRAAx] failedFloorAt one J L S H j u)
    (hx : Γ ⊢[PRAAx] canonical x)
    (hDc : Γ ⊢[PRAAx] le one Dc) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (caps : Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count towerLevel)))
      (charData towerLevel J k kp) (succ (count towerLevel)) x one Dc (charCap towerLevel J))
    (low : Γ ⊢[PRAAx] lower (evaluate (characterTable towerLevel J k kp) x) a D)
    (close : Γ ⊢[PRAAx] distanceBounded (evaluate (source towerLevel J (succ kp)) x)
      (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
        (chartPoint (vertexCenter J S H j) u)) e F)
    (size : Γ ⊢[PRAAx] lt
      ((e*unit (prescribedStage one J L)+(num 4779*costCap towerLevel J)*F)*
        (D * pw (charCap towerLevel J) (count towerLevel)))
      (a*(F*unit (prescribedStage one J L)))) :
    Γ ⊢[PRAAx] φ :=
  margin_small_absurd_near towerLevel J k kp x Dc a D
    (evaluate (source towerLevel J (succ (reportSplitStage towerLevel J L)))
      (chartPoint (vertexCenter J S H j) u))
    (num 4779*costCap towerLevel J) (unit (prescribedStage one J L)) e F φ hx hDc hD
    (unit_positive _) hF caps low
    (failed_floor_small J L S H j u hL hS hH hj hu hhalf hab failed) close size

end Node

#print axioms character_table_congr
#print axioms size_of_room
#print axioms small_of_guards
#print axioms node_margin_absurd
#print axioms node_margin_absurd_near
#print axioms node_margin_absurd_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FloorFromMarginNode

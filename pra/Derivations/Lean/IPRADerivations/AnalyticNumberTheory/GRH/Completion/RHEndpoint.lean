import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHEndpointUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHEndpointCharacters

/-!
# The closed judgment `RiemannIPRA.RH` from the floors at modulus one

`RetainedMeshFloorGoal.grh_of_mesh_floors` derives `[] ⊢ RiemannIPRA.GRH` from four floors on
stored tables, stated in the divisor context: for a free degree offset `d₀`, a free cutoff offset
`t` and a free divisor `q` of the degree `d₀ + 1` with `q ≤ isqrt (t + 100)`. This module derives
`[] ⊢ RiemannIPRA.RH`, the sentence with `d₀ = 0`, from the same floors at the modulus `q = 1`
only. The proof instantiates the chain of receivers at the degree `0 + 1` (`RHEndpointCore`,
`RHEndpointUnit`); it does not pass through `RiemannIPRA.GRH`, and no hypothesis mentions a modulus
other than the term `1`.

The variable of the hypotheses is the cutoff offset `t = var 0 : PTm 1`. With `n = t + 100`
(`cutoff`), the context is `unitContext = [unitGuards]`:

  `n > (500 · (m+1)³)²` and `n > 361 · (m+1)⁷ · (1 + blog (2n))⁴` at `m = 0 + 1`,

that is `n > 16 000 000` and `n > 46208 · (1 + blog (2n))⁴`. The hypotheses of the divisor context
`q ∣ m` and `q ≤ isqrt n` are not part of it: at `q = 1` they are derivable.

Proved:

* `rh_of_mesh_floors`: `[] ⊢ RiemannIPRA.RH` from `SourceNodeFloor unitContext n n 1`,
  `SourceNodeFloor unitContext n (2n) 1`, `RetainedMeshFloor unitContext n n 1` and
  `RetainedMeshFloor unitContext n (2n) 1`, by the route of `grh_of_mesh_floors`;
* `rh_of_source_floors`: `[] ⊢ RiemannIPRA.RH` from the two source floors alone. The two retained
  floors hold at the modulus `1` (`RHEndpointCharacters.mesh_floor_at_one`): the modulus `1` has no
  nonprincipal character, `count 1 = 0`, so their context is contradictory.

What the two remaining floors say. Put `q = 1`, `y ∈ {n, 2n}`, `J = reportJT 1 y`
(`= H₀ + 10 + 10⁶ · 21² · (y + H₀ + 1)³` with `H₀ = ⌈√y⌉`), `L = reportLT n` (the least `e ≥ 1` with
`2^e > 2n`, up to the convention of `strictBinaryLength`), `H = J + 8`, the counted resolution
`D = resolutionT 1 L H`, the grid denominator `S = denominatorT 1 L H D`, the stage
`K = reportSplitStage 1 J L + 1`, the mesh exponent `μ = meshExponent 1 J L`, and
`P = source 1 J K`, the stored Taylor table, at the stage `K`, of the regularized principal function
of the modulus `1`, which is `(s − 1) ζ(s)`, in the coordinate `z = s − 1024 (J + 12)²` centred at
the integer anchor (in the standard model `P(z)` is within `2^(-K)` of that function for
`|z| ≤ 1024 (J + 12)² − 1/64`: `PrincipalTaylorScheduledTable.read_scheduled_error`).
`SourceNodeFloor unitContext n y 1` is one derivation, with three further free variables (a column
`i`, a row `j` and a list index `k`), of

  `|P(z)| ≥ 3 / 2^(μ+2)`

at the chart point `z = c_j + (15/8) u`, where `u` is the `k`-th entry of the signed chart list
`grid 1 M` (`M` the clearance mesh) and `c_j = vertexCenter J S H j` is the centre of the chart of
the row `j`, in the context that says: `i < 2S` is a left column at or after the first active
column, `j ≤ 2HS`, `u` is a listed sample in the unit disk within `(M + B)/(BM)` of the chart
coordinate of the vertex of the column `i` (`B = 2^(separationPrecision L)`), and the node is
outside the thirteen paid regions `PrincipalSourceFloorNode.paidGuards`. At `q = 1` the first of
these guards (`outsideComputedPower`) contains the disjunct `q < 2`, which holds.

Not proved: `SourceNodeFloor unitContext cutoff cutoff one` and
`SourceNodeFloor unitContext cutoff (two*cutoff) one`. They are the hypotheses `floorN`, `floor2N`
of both theorems, and the only hypotheses of `rh_of_source_floors`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpoint

open_ipra
open CompletionPointwise (retained_of_slots)
open PrincipalSourceFloor (SourceNodeFloor principal_report_of_source_floor)
open RetainedMeshFloorGoal (RetainedMeshFloor slot_goal_of_mesh_floor)
open RHEndpointCharacters (retained_report_at_one)
open RHEndpointUnit (cutoff unitContext rh_of_unit_reports)

/-- The cutoff is at least `100`. -/
theorem cutoff_ge : unitContext ⊢[PRAAx] le (num 100) cutoff :=
  le_add_left (num 100) (var 0)

/-- The doubled cutoff is at least `100`. -/
theorem double_cutoff_ge : unitContext ⊢[PRAAx] le (num 100) (two*cutoff) :=
  le_trans cutoff_ge (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right cutoff Common.one_le_two))

/-- **`RiemannIPRA.RH` from four floors at modulus one.** The source node floor of the principal
function and the mesh floor of the retained characters, each at the cutoffs `n` and `2n`, at the
modulus `1` and the degree `1`, give `[] ⊢ RiemannIPRA.RH`. -/
theorem rh_of_mesh_floors
    (floorN : SourceNodeFloor unitContext cutoff cutoff one)
    (floor2N : SourceNodeFloor unitContext cutoff (two*cutoff) one)
    (retainedN : RetainedMeshFloor unitContext cutoff cutoff one)
    (retained2N : RetainedMeshFloor unitContext cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_unit_reports
    (principal_report_of_source_floor cutoff cutoff one (le_refl one) cutoff_ge floorN)
    (principal_report_of_source_floor cutoff (two*cutoff) one (le_refl one) cutoff_ge floor2N)
    (retained_of_slots cutoff cutoff one
      (slot_goal_of_mesh_floor cutoff cutoff one (le_refl one) cutoff_ge cutoff_ge retainedN))
    (retained_of_slots cutoff (two*cutoff) one
      (slot_goal_of_mesh_floor cutoff (two*cutoff) one (le_refl one) cutoff_ge double_cutoff_ge
        retained2N))

/-- **`RiemannIPRA.RH` from the two source floors at modulus one.** The retained inputs are void
at the modulus `1`. -/
theorem rh_of_source_floors
    (floorN : SourceNodeFloor unitContext cutoff cutoff one)
    (floor2N : SourceNodeFloor unitContext cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_unit_reports
    (principal_report_of_source_floor cutoff cutoff one (le_refl one) cutoff_ge floorN)
    (principal_report_of_source_floor cutoff (two*cutoff) one (le_refl one) cutoff_ge floor2N)
    (retained_report_at_one cutoff cutoff) (retained_report_at_one cutoff (two*cutoff))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpoint

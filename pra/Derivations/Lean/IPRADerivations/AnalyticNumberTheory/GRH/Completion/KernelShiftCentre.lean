import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerSum
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The centre quadrature of the window bridge in closed form

Notation of `WindowBridgeSum`: a grid `g` at the datum `x` has the nodes `y_i = a_i/b`,
`a_i = b + o + i` (`b = 2^v`, offset `o`), the negative centre `c₋` over the factorial `F` of the
horizon, and for Mellin parameters `p z B` the Mellin power `M_i = point(p, z/B + 1, y_i)
≈ y_i^(z/B) = y_i^(-s')` (`z/B = -s'`). The centre quadrature of the bridge is
`Σ_{i<N} M_i · c₋/(bF) = C · Σ_{i<N} (1/b) y_i^(-s')` with `C = c₋/F` (`centreConstant`).

Notation of `PrimeRemainderMellinPowerSum` with the Mellin parameter `z' = z/B + 1` (`shifted z B`
over `B`): the quadrature `Q = Σ_{i<N} (1/b) point(p, z', B, a₀+i, b)` on the nodes from
`a₀ = b + o` (`lowNode`), and the primitive difference
`primitiveDiff = (1/(z'/B)) (point(p, z'+1, (a₀+N)/b) - point(p, z'+1, a₀/b))
≈ (hi^(1-s') - lo^(1-s'))/(1-s') = ∫_lo^hi y^(-s') dy`, `lo = a₀/b`, `hi = (a₀+N)/b`.

Proved here, as object derivations for free terms:

* `centre_row`, `centre_sum`: the centre quadrature is exactly `C · Q`;
* `centre_closed_form`: under the hypotheses of `PrimeRemainderMellinPowerSum.dyadic_mellin_power`
  (`z'/B` separated from `0`, i.e. `s' ≠ 1`; the compact source bound of radius `R` of the power
  `z'+1`; `a₀ + N ≤ T b`; `R + 1 ≤ a₀`; the clock `2v ≤ p`):

      | Σ_{i<N} M_i c₋/(bF) - C · primitiveDiff | ≤ c₋ · cost(R, B, T) / (F 2^v),

  `cost(R, B, T) = B T (curvature + clockCost)` (`PrimeRemainderMellinPowerSum.cost`);
* `centre_split`, `centre_closed_form_split`: the closed form is the head minus the tail,

      C · primitiveDiff = (C/(z'/B)) · hi^(z'/B) - (C/(z'/B)) · lo^(z'/B)
                        = C lo^(1-s')/(s'-1) - C hi^(1-s')/(s'-1),

  with the two boundary samples `point(p, z'+1, ·)` explicit. With the offset `o = 0` the lower
  node is `lo = 1` and the head term is `C/(s'-1)` up to the sampling error of the power at `1`.

Not proved here: the displayed hypotheses of `dyadic_mellin_power` (separation, the compact source
bound, the range and clock conditions) are explicit hypotheses of `centre_closed_form`; the
sampled power at `lo = 1` is not identified with `1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftCentre

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (inverse separated)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at termsEqual)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalRoundedPower (distance_mul_left)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen)
open PrimeRemainderMellinPowerCell (panel)
open PrimeRemainderMellinPowerSum (panelBody quadrature primitiveDiff boundary cost panel_body_at
  dyadic_mellin_power)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeNode (centreShare)
open WindowBridgeSum (times times_at centreBody centre_body_at mellinBody mellinPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The constant `C = c₋/F` of the centre. -/
def centreConstant (g : Grid) (x : PTm n) : PTm n :=
  radiusPoint (scalarAt g.centerNeg x) (fact (scalarAt g.source.horizon x))

/-- The lowest node numerator `a₀ = b + o`. -/
def lowNode (g : Grid) (x : PTm n) : PTm n := nodeDen g x+scalarAt g.offset x

theorem mellin_body_at (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    inst2 (mellinBody g p z B) i x = mellinPower g p z B i x := by
  simp [inst2, mellinBody, mellinPower, nodeNum, nodeDen, point, subst_scalarAt]

/-- **One row**: `M_i · c₋/(bF) = C · (1/b) point(p, z', B, a₀ + i, b)`. -/
theorem centre_row (g : Grid) (p z B : PTm 1) (i x : PTm n) :
    Γ ⊢[PRAAx] qmul (mellinPower g p z B i x) (centreShare g x) ≐
      qmul (centreConstant g x)
        (panel (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) (lowNode g x+i) (nodeDen g x)) := by
  let b := nodeDen g x
  let o := scalarAt g.offset x
  let F := fact (scalarAt g.source.horizon x)
  let c := scalarAt g.centerNeg x
  let px := scalarAt p x
  let zx := shifted (scalarAt z x) (scalarAt B x)
  let Bx := scalarAt B x
  let P := point px zx Bx (b+o+i) b
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have hF : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive _
  have time : Γ ⊢[PRAAx] b+(o+i) ≐ b+o+i := by ipra_ring
  have eP : Γ ⊢[PRAAx] point px zx Bx (b+(o+i)) b ≐ point px zx Bx (b+o+i) b := by
    ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl px, .eqRefl zx, .eqRefl Bx, time, .eqRefl b] using [point]
  have alg : Γ ⊢[PRAAx] qmul P (radiusPoint c (b*F)) ≐ qmul (radiusPoint c F) (qmul (radiusPoint one b) P) := by
    ipra_gauss_eq with [hb, hF] using [radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]
  exact (qmul_congr eP (.eqRefl _)).eqTrans alg

/-- **The centre quadrature is `C · Q`.** -/
theorem centre_sum (g : Grid) (p z B : PTm 1) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (times (mellinBody g p z B) (centreBody g)) N x ≐
      qmul (centreConstant g x)
        (quadrature (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) (lowNode g x) (nodeDen g x) N) := by
  have rows : Γ ⊢[PRAAx] termsEqual (times (mellinBody g p z B) (centreBody g)) (multiplyBody panelBody) N x
      (pairT (centreConstant g x) (PrimeRemainderMellinPowerSum.data (scalarAt p x)
        (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) (lowNode g x) (nodeDen g x))) := by
    unfold termsEqual
    refine .allI (.impI ?_)
    let x' : PTm (n+1) := Syn.shift x
    let D := PrimeRemainderMellinPowerSum.data (scalarAt p x') (shifted (scalarAt z x') (scalarAt B x'))
      (scalarAt B x') (lowNode g x') (nodeDen g x')
    have row := centre_row (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) g p z B (var 0) x'
    have rhs := (multiply_body_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) panelBody
      (centreConstant g x') (var 0) D).eqTrans
      (qmul_congr (.eqRefl _) (panel_body_at _ _ _ _ _ (var 0)))
    simp only [times_at, mellin_body_at, centre_body_at]
    simpa [x', D, Syn.shift, centreConstant, lowNode, nodeDen, subst_scalarAt, GaussianCoefficientNameBounds.subst_unit,
      PrimeRemainderMellinPowerSum.subst_data, GaussianDominantPairAlgebra.subst_radiusPoint] using row.eqTrans rhs.eqSymm
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ N x _ rows).eqTrans
    (GaussianRationalFiniteSum.sum_multiply panelBody _ N _)

/-- **The centre quadrature in closed form**, within `c₋ · cost/(F 2^v)`. -/
theorem centre_closed_form (g : Grid) (p z B : PTm 1) (N x R T : PTm n)
    (sep : Γ ⊢[PRAAx] separated (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x))
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source
      (shifted (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x)) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (lowNode g x+N) (T*nodeDen g x)) (small : Γ ⊢[PRAAx] le (R+one) (lowNode g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x)) :
    Γ ⊢[PRAAx] distanceBounded (sum (times (mellinBody g p z B) (centreBody g)) N x)
      (qmul (centreConstant g x)
        (primitiveDiff (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x) (lowNode g x)
          (nodeDen g x) N))
      (scalarAt g.centerNeg x*cost R (scalarAt B x) T) (fact (scalarAt g.source.horizon x)*nodeDen g x) := by
  have hF : Γ ⊢[PRAAx] le one (fact (scalarAt g.source.horizon x)) := GammaEulerMesh.factorial_positive _
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have dm := dyadic_mellin_power (scalarAt p x) (shifted (scalarAt z x) (scalarAt B x)) R (scalarAt B x) T
    (lowNode g x) (scalarAt g.gridClock x) N sep hc (le_add_right _ _) ht small clock
  have sc := distance_mul_left hF hb (radius_bounded (scalarAt g.centerNeg x) _ hF) dm
  exact distance_congr (centre_sum g p z B N x).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ (positive_product _ _ hF hb) sc)

/-- `C (I (X - Y)) = (C I) X - (C I) Y`. -/
theorem centre_split (C I X Y : PTm n) :
    Γ ⊢[PRAAx] qmul C (qmul I (qsub X Y)) ≐ qsub (qmul (qmul C I) X) (qmul (qmul C I) Y) := by
  ipra_gauss_eq

/-- **Head minus tail**: the centre quadrature against `(C/(z'/B)) hi^(z'/B) - (C/(z'/B)) lo^(z'/B)`. -/
theorem centre_closed_form_split (g : Grid) (p z B : PTm 1) (N x R T : PTm n)
    (sep : Γ ⊢[PRAAx] separated (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x))
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source
      (shifted (shifted (scalarAt z x) (scalarAt B x)) (scalarAt B x)) R (scalarAt B x) one)
    (ht : Γ ⊢[PRAAx] le (lowNode g x+N) (T*nodeDen g x)) (small : Γ ⊢[PRAAx] le (R+one) (lowNode g x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x+scalarAt g.gridClock x) (scalarAt p x)) :
    let z' := shifted (scalarAt z x) (scalarAt B x)
    let K := qmul (centreConstant g x) (inverse z' (scalarAt B x))
    Γ ⊢[PRAAx] distanceBounded (sum (times (mellinBody g p z B) (centreBody g)) N x)
      (qsub (qmul K (point (scalarAt p x) (shifted z' (scalarAt B x)) (scalarAt B x) (lowNode g x+N) (nodeDen g x)))
        (qmul K (point (scalarAt p x) (shifted z' (scalarAt B x)) (scalarAt B x) (lowNode g x) (nodeDen g x))))
      (scalarAt g.centerNeg x*cost R (scalarAt B x) T) (fact (scalarAt g.source.horizon x)*nodeDen g x) := by
  intro z' K
  exact distance_congr (.eqRefl _) (centre_split _ _ _ _) (.eqRefl _) (.eqRefl _)
    (centre_closed_form g p z B N x R T sep hc ht small clock)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelShiftCentre

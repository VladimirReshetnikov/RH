import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierBilateralGrid
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierEndpointBounds
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifferenceAlgebra

/-! Once the actual finite endpoints are funded, the Fourier derivative
relation holds on the native bilateral moment quadratures with no
endpoint term in its conclusion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierMomentRelation

open_ipra
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierBilateralGrid (endpoint excess_clock_bilateral_moments)
open GaussianFourierEndpointBounds (inner_seam outer_endpoint)
open GaussianFourierGridRate (intercept curvature rounding)
open GaussianFourierGridTelescope (gridData gridBody grid_at nodeValue subst_nodeValue)
open GaussianFourierMomentGrid (zeroMoment firstMoment)
open GaussianFourierPhasePoint (point)
open GaussianFourierProductCell (observation)
open GaussianNamedDifferenceAlgebra (rational_shuffle)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono norm_from_distance_same distance_symmetric)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open MetricTactics (bounded_difference_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_node (negative : Bool) (p R k b a C E N c d i T : PTm n)
    (h : Γ ⊢[PRAAx] a*N+C*i ≐ T) :
    Γ ⊢[PRAAx] inst2 (gridBody false negative) i (gridData p R k b a C E N c d) ≐
      observation negative p R k b T (E*N) c d := by
  have read := grid_at (Γ := Γ) false negative i p R k b a C E N c d
  change Γ ⊢[PRAAx] inst2 (gridBody false negative) i (gridData p R k b a C E N c d) ≐
    nodeValue false negative p T (E*N) R k b c d C
  refine read.eqTrans ?_
  ipra_congr (nodeValue false negative (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl p, h, .eqRefl (E*N), .eqRefl R, .eqRefl k, .eqRefl b, .eqRefl c, .eqRefl d, .eqRefl C]
    using [subst_nodeValue]

private theorem finite_endpoints (s p R k b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E)))
    (inner : Γ ⊢[PRAAx] le ((num 18*(k*a))*unit s) (b*E))
    (outer : let T := c*(((a+C)*N)*((a+C)*N))
             let D := d*((E*N)*(E*N))
             Γ ⊢[PRAAx] le ((num 3*D*(unit p+two*T))*unit s) (T*unit p)) :
    Γ ⊢[PRAAx] bounded (qsub (endpoint false p R k b a C E N c d) (endpoint true p R k b a C E N c d))
      (num 3) (unit s) := by
  let X := (a+C)*N
  let Y := a*N
  let B := E*N
  let T := c*(X*X)
  let D := d*(B*B)
  let V := unit s
  let p₁ := observation false p R k b X B c d
  let p₀ := observation false p R k b Y B c d
  let m₁ := observation true p R k b X B c d
  let m₀ := observation true p R k b Y B c d
  have hY := positive_product (Γ := Γ) a N ha hN
  have hB := positive_product (Γ := Γ) E N hE hN
  have hX : Γ ⊢[PRAAx] le one X :=
    positive_product _ _ (le_trans ha (le_add_right a C)) hN
  have hT : Γ ⊢[PRAAx] le one T := by ipra_pos with [hc, hX] using [T]
  have hV := unit_positive (Γ := Γ) s
  have phaseTop : Γ ⊢[PRAAx] le (k*X) (R*(b*B)) :=
    le_congr (by unfold X; ipra_ring) (by unfold B; ipra_ring) (mul_le_mul_right N phaseCap)
  have pBound := bounded_radius_mono p₁ _ _ one V (positive_product _ _ hT (unit_positive p)) hV
    (le_congr (.eqRefl _) (one_mul _).eqSymm outer)
    (outer_endpoint false p R k b X B c d hR hb hX hB hc hd phaseTop)
  have mBound := bounded_radius_mono m₁ _ _ one V (positive_product _ _ hT (unit_positive p)) hV
    (le_congr (.eqRefl _) (one_mul _).eqSymm outer)
    (outer_endpoint true p R k b X B c d hR hb hX hB hc hd phaseTop)
  have hSeam : Γ ⊢[PRAAx] le (num 18*(k*Y)*V) (b*B) :=
    le_congr (by dsimp only [Y, V]; ipra_ring) (by unfold B; ipra_ring) (mul_le_mul_right N inner)
  have enough : Γ ⊢[PRAAx] le one (num 18 : PTm n) := by ipra_le 17
  have gain : Γ ⊢[PRAAx] le one (num 18*V) := positive_product _ _ enough hV
  have near : Γ ⊢[PRAAx] le (k*Y) (b*B) :=
    le_trans (le_congr (Common.mul_one_right (k*Y)) (by ipra_ring) (mul_le_mul_left (k*Y) gain)) hSeam
  have seam := distance_radius_mono p₀ m₀ _ _ one V (positive_product _ _ hb hB) hV
    (le_congr (.eqRefl _) (one_mul _).eqSymm hSeam) (inner_seam p R k b Y B c d hb hY hB hc hd near)
  have cap := bounded_difference_same hV (bounded_difference_same hV pBound mBound) seam
  have head (negative : Bool) : Γ ⊢[PRAAx] endpoint negative p R k b a C E N c d ≐
      qsub (observation negative p R k b X B c d) (observation negative p R k b Y B c d) :=
    qsub_congr (read_node negative p R k b a C E N c d N X (by unfold X; ipra_ring))
      (read_node negative p R k b a C E N c d zero Y (by unfold Y; ipra_ring))
  have rearrange := (qsub_congr (head false) (head true)).eqTrans (rational_shuffle p₁ p₀ m₁ m₀)
  exact bound_congr rearrange.eqSymm (by ipra_ring) (.eqRefl _) cap

/-- With both endpoint errors paid, the phase times the zeroth moment
and the real Gaussian drift times the first moment cancel to five
dyadic units. The grid observables retain their original clocks. -/
theorem funded_fourier_moment_relation (s p R k b a C E N c d : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le one a)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (phaseCap : Γ ⊢[PRAAx] le (k*(a+C)) (R*(b*E)))
    (small : Γ ⊢[PRAAx] le (c*(C*(intercept a C*N))) (d*((E*N)*(E*N))))
    (phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*(E*N)))
    (mesh : Γ ⊢[PRAAx] le (curvature R k b a C E c d*unit (succ s)) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ s)) (unit p))
    (inner : Γ ⊢[PRAAx] le ((num 18*(k*a))*unit s) (b*E))
    (outer : let T := c*(((a+C)*N)*((a+C)*N))
             let D := d*((E*N)*(E*N))
             Γ ⊢[PRAAx] le ((num 3*D*(unit p+two*T))*unit s) (T*unit p)) :
    let mass := qadd (zeroMoment false p R k b a C E N c d) (zeroMoment true p R k b a C E N c d)
    let first := qsub (firstMoment false p R k b a C E N c d) (firstMoment true p R k b a C E N c d)
    Γ ⊢[PRAAx] bounded (qadd (qmul (point false k b) mass) (qmul (decayPoint (two*c) d) first))
      (num 5) (unit s) := by
  intro mass first
  have near := excess_clock_bilateral_moments s p R k b a C E N c d
    hR hb ha hC hE hN hc hd phaseCap small phaseSmall mesh clock
  have cap := finite_endpoints s p R k b a C E N c d hR hb ha hE hN hc hd phaseCap inner outer
  have hs := unit_positive (Γ := Γ) s
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (norm_from_distance_same hs (distance_symmetric _ _ _ _ hs near) cap)

#print axioms funded_fourier_moment_relation

end LeanProofs.IPRA.Analysis.GaussianFourierMomentRelation

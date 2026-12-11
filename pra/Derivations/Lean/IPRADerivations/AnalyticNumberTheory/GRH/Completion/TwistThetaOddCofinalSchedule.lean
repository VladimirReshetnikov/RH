import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddRows

/-! An odd Fourier schedule at arbitrary positive conductor. Choose
the two retained heads before the square-root observation, then drive
both phase and Gaussian clocks past any prescribed minima. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianFourierOddPeriodization (period subst_period)
open GaussianFourierOddPeriodizationTail (clockCost subst_clockCost periodization_tail)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaOddFejerFunding (panelFloor)
open TwistThetaOddMeshSchedule (blocks modes accuracy phase phase_guards)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddModeModels (evaluationClock endpoint)
open TwistThetaOddReciprocalPayment (charge)
open TwistThetaOrdinaryOddRows (rows_with_ratio)
open TwistThetaOrdinaryOddSchedule (floor grid_guards)
open TwistThetaOrdinaryOddSpatialFunding (coefficient_guards tail_ratio)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaOrdinaryResidueComparison (comparisons)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

private theorem tail_at (p c d P K S t L r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hS : Γ ⊢[PRAAx] le one S) (height : Γ ⊢[PRAAx] le S K) (hr : Γ ⊢[PRAAx] lt r P)
    (ratio : Γ ⊢[PRAAx] le (d*d) (pw L (num 4)*(c*c)))
    (reserve : Γ ⊢[PRAAx] le (num 48*pw L (num 4)*unit t) S)
    (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded (period p c d P S r) (period p c d P K r) one (unit t) := by
  let B := monus K S
  have shape : Γ ⊢[PRAAx] K ≐ S+B := eq_add_of_le height
  have read : Γ ⊢[PRAAx] period p c d P K r ≐ period p c d P (S+B) r := by
    ipra_congr (period (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, .eqRefl c, .eqRefl d, .eqRefl P, shape, .eqRefl r] using [subst_period]
  have cost : Γ ⊢[PRAAx] clockCost c K ≐ clockCost c (S+B) := by
    ipra_congr (clockCost (var 0) (var 1) : PTm 2) with [.eqRefl c, shape] using [subst_clockCost]
  have raw := periodization_tail p c d P r S B hP hc hd hS (le_of_lt hr)
    (le_congr cost (.eqRefl _) hour)
  have pay : Γ ⊢[PRAAx] le (num 48*(d*d)*unit t) (one*((c*c)*S)) := by
    ipra_le 48*𝔞 (unit t)*sl ratio+𝔞 (c*c)*sl reserve
  have hC := positive_product _ _ hc hc
  exact distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hC hS) (unit_positive t) pay raw))

theorem reduce (p c d P K S l N U V q z t L : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hS : Γ ⊢[PRAAx] le one S) (height : Γ ⊢[PRAAx] le S K)
    (ratio : Γ ⊢[PRAAx] le (d*d) (pw L (num 4)*(c*c)))
    (reserve : Γ ⊢[PRAAx] le (num 48*pw L (num 4)*unit t) S)
    (hour : Γ ⊢[PRAAx] le (clockCost c K) (unit p))
    (full : Γ ⊢[PRAAx] comparisons p c d P K l N U V q z (num 14) (unit t)) :
    Γ ⊢[PRAAx] comparisons p c d P S l N U V q z (num 15) (unit t) := by
  unfold comparisons at full ⊢
  ipra_enter [hr] with [hP, hc, hd, hS, height, ratio, reserve, hour] using [Syn.shift, subst_unit, subst_clockCost]
  ipra_scope r sh Δ shifting [p, c, d, P, K, S, t, L]
  have near := tail_at p' c' d' P' K' S' t' L' r hP hc hd hS height hr ratio reserve hour
  have high := full.allOpen.wk.impE hr
  simp only [Syn.shift, subst_unit, PTm.subst_num] at high ⊢
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t') near high)

/-- Keep the independently chosen spatial and reciprocal lengths S, N
through the odd Gaussian synthesis. -/
theorem fixed_rows (P U V z t L N h S R E : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hU : Γ ⊢[PRAAx] le one U)
    (time : Γ ⊢[PRAAx] le U V) (back : Γ ⊢[PRAAx] le V (L*(P*U)))
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (tail : Γ ⊢[PRAAx] le (cap P L*unit t) N)
    (reserve : Γ ⊢[PRAAx] le (num 48*pw L (num 4)*unit t) S)
    (root : Γ ⊢[PRAAx] le (charge t N V z L) (rootDenominator h))
    (snapshot : Γ ⊢[PRAAx] le (charge t N V z L) (unit h)) :
    let c := numeratorSquare h P U
    let d := denominatorSquare h V
    let J := P*blocks t c d (N+two*N*N*cap P L*unit t)
    let a := accuracy t J c d (floor S R (charge t N V z L) zero zero d J)
    let M := panelFloor t a J c d
    let m := evaluationClock M a J c d z
    let l := phase t a J c d z M E
    Γ ⊢[PRAAx] le R m ⋏ le E l ⋏ comparisons m c d P S l N U V m z (num 15) (unit t) := by
  intro c d J a M m l
  let j := blocks t c d (N+two*N*N*cap P L*unit t)
  let K := endpoint M a J c d z
  ipra_rcases coefficient_guards h P U V hP hU (le_trans hU time) as ⟨hc, hd⟩
  ipra_rcases modes P t c d (N+two*N*N*cap P L*unit t) hP as ⟨hj, hm, size⟩
  ipra_rcases grid_guards t J c d z S R (charge t N V z L) zero zero hd hm
    as ⟨enough, height, hour, reference, pi, _, _, late, value, paid⟩
  ipra_rcases phase_guards (Γ := Γ) t a J c d z M E as ⟨energy, roots, fourier, phaseCost⟩
  have high := (rows_with_ratio P U V z t L N h j a M l hP hU time back hN hj
    (le_trans (le_add_right _ _) size) tail (le_trans (le_add_left _ _) size))
    hm enough (le_refl _) roots fourier phaseCost paid root snapshot reference pi value
  exact .andI late (.andI energy (reduce m c d P K S l N U V m z t L hP hc hd hS height
    (tail_ratio h P U V L back) reserve hour high))

#print axioms reduce
#print axioms fixed_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOddCofinalSchedule

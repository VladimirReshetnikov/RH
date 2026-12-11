import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierCandidateErrorBudget
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyErrorBudget
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyMesh
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMassBound

/-! A common funded frequency mesh turns the bilateral moment residual
into the finite Fourier comparison with an explicit dyadic error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierFundedMesh

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (decayPoint subst_decayPoint)
open GaussianFourierCandidateErrorBudget (candidateCost candidateClockCost stepSizeCost funded_gaussian_step)
open GaussianFourierFrequencyErrorBudget (frequencyCost frequencyClockCost residualCost funded_frequency_step)
open GaussianFourierFrequencyMesh (finite_fourier_frequency_prefix meshSteps subst_mass)
open GaussianFourierFrequencyRecurrence (mass moment)
open GaussianFourierGaussianRecurrence (gaussian multiplier)
open GaussianFourierGridTelescope (subst_gridData)
open GaussianFourierMassBound (mass_bound)
open GaussianFourierMomentGrid (firstMoment)
open GaussianFourierPhasePoint (point subst_point)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (subst_sum)
open GaussianRationalHorner (canonical positive_product qadd qadd_canonical qmul subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded qsub subst_qsub)
open GaussianRationalRiemannRefinement (leftSum subst_weight)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_moment {m : ℕ} (σ : Fin n → PTm m) (p R k b a C E N c d : PTm n) :
    Syn.subst σ (moment p R k b a C E N c d) =
      moment (Syn.subst σ p) (Syn.subst σ R) (Syn.subst σ k) (Syn.subst σ b) (Syn.subst σ a)
        (Syn.subst σ C) (Syn.subst σ E) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ d) := by
  simp only [moment, firstMoment, leftSum, subst_qsub, subst_qmul, subst_sum, subst_weight, subst_gridData]

/-- The spatial first-moment identity is funded uniformly before
applying the finite induction over frequency. -/
def spatialResiduals (s F p R e b₀ a C E N c d : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift F) ⟶
    let sh (t : PTm n) := Syn.shift t
    let k := sh e*var 0
    let b := sh b₀*sh F
    let V := mass (sh p) (sh R) k b (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
    let X := moment (sh p) (sh R) k b (sh a) (sh C) (sh E) (sh N) (sh c) (sh d)
    bounded (qadd (qmul (point false k b) V) (qmul (decayPoint (two*sh c) (sh d)) X)) one (unit (sh s)))

ipra_subst spatialResiduals [Syn.subst_shift, Syn.shift_subst, subst_moment, subst_mass, unit, pw,
  subst_ap2, two, one, PTm.subst_succ, PTm.subst_zero]

private theorem spatial_at (s F p R e b₀ a C E N c d i : PTm n)
    (rows : Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ a C E N c d) (hi : Γ ⊢[PRAAx] lt i F) :
    let k := e*i
    let b := b₀*F
    Γ ⊢[PRAAx] bounded
      (qadd (qmul (point false k b) (mass p R k b a C E N c d))
        (qmul (decayPoint (two*c) d) (moment p R k b a C E N c d))) one (unit s) := by
  have atI := rows.allE i
  simp only [Fm.subst_imp, subst_lt, subst_bounded, subst_mass, subst_moment, subst_qadd, subst_qmul,
    subst_point, subst_decayPoint, unit, pw, subst_ap2, PTm.subst_mul, two, one, PTm.subst_succ,
    PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at atI
  exact atI.impE hi

private theorem mesh_row (t s p R F i e b₀ a C E N c d T Z L : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (he : Γ ⊢[PRAAx] le one e) (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i F) (width : Γ ⊢[PRAAx] le (a+C) (E*T))
    (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀)) (phaseStep : Γ ⊢[PRAAx] le (e*T) F)
    (meshPay : Γ ⊢[PRAAx] le (frequencyCost t R e T) F)
    (clockPay : Γ ⊢[PRAAx] le (frequencyClockCost t R F T) (unit p))
    (residualPay : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)))
    (stepPay : Γ ⊢[PRAAx] le (stepSizeCost e d) F)
    (gaussianPay : Γ ⊢[PRAAx] le (candidateCost t L e b₀ c d) F)
    (gaussianClock : Γ ⊢[PRAAx] le (candidateClockCost t L F) (unit p))
    (anchor : Γ ⊢[PRAAx] bounded Z L one) (rows : Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ a C E N c d) :
    let b := b₀*F
    let k := e*i
    let j := e*succ i
    let w := multiplier k e b c d
    Γ ⊢[PRAAx] bounded w one one ⋏
      (distanceBounded (mass p R j b a C E N c d) (qmul w (mass p R k b a C E N c d)) one (F*unit t) ⋏
       distanceBounded (gaussian p j b c d Z) (qmul w (gaussian p k b c d Z)) one (F*unit t)) := by
  intro b k j w
  have hj : Γ ⊢[PRAAx] j ≐ k+e := mul_succ e i
  have atMost := mul_le_mul_left e hi
  have capK : Γ ⊢[PRAAx] le ((k+e)*(a+C)) (R*(b*E)) := by
    have first := Common.mul_le_mul (le_congr hj (.eqRefl _) atMost) width
    have second := mul_le_mul_right (F*E) phaseCap
    exact le_trans first (le_congr (by ipra_ring) (by unfold b; ipra_ring) second)
  have small : Γ ⊢[PRAAx] le (e*(a+C)) (b*E) := by
    have first := mul_le_mul_left e width
    have grow : Γ ⊢[PRAAx] le F b := le_congr (one_mul F) (.eqRefl b) (mul_le_mul_right F hb₀)
    exact le_trans first (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right E (le_trans phaseStep grow)))
  have actual := funded_frequency_step t s p R k e b₀ a C E N c d F T hR hb₀ hF ha hE hN hc hd
    width capK small meshPay clockPay residualPay (spatial_at s F p R e b₀ a C E N c d i rows hi)
  have comparison := funded_gaussian_step t p k e b₀ c d F Z L he hb₀ hF hc hd (mul_le_mul_left e (le_of_lt hi))
    stepPay gaussianPay gaussianClock anchor
  have readF : Γ ⊢[PRAAx] mass p R (k+e) b a C E N c d ≐ mass p R j b a C E N c d := by
    ipra_congr (mass (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [.eqRefl p, .eqRefl R, hj.eqSymm, .eqRefl b, .eqRefl a, .eqRefl C, .eqRefl E, .eqRefl N,
        .eqRefl c, .eqRefl d] using [subst_mass]
  have readG : Γ ⊢[PRAAx] gaussian p (k+e) b c d Z ≐ gaussian p j b c d Z := by
    ipra_congr (gaussian (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p, hj.eqSymm, .eqRefl b, .eqRefl c, .eqRefl d, .eqRefl Z]
  exact .andI comparison.andE₁
    (.andI (GaussianRationalDistanceOrder.distance_congr readF
      (GaussianRationalPowerAlgebra.qmul_commutative (mass p R k b a C E N c d) w) (.eqRefl _) (.eqRefl _) actual)
      (GaussianRationalDistanceOrder.distance_congr readG (.eqRefl _) (.eqRefl _) (.eqRefl _) comparison.andE₂))

set_option maxHeartbeats 750000 in
/-- With both local errors paid on one finite frequency mesh, the
Gaussian comparison holds at any prefix without changing the grid. -/
theorem funded_fourier_prefix (t s p R F i e b₀ a C E N c d T Z L V : PTm n)
    (hi : Γ ⊢[PRAAx] le i F) (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (he : Γ ⊢[PRAAx] le one e) (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (width : Γ ⊢[PRAAx] le (a+C) (E*T))
    (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀)) (phaseStep : Γ ⊢[PRAAx] le (e*T) F)
    (meshPay : Γ ⊢[PRAAx] le (frequencyCost t R e T) F)
    (clockPay : Γ ⊢[PRAAx] le (frequencyClockCost t R F T) (unit p))
    (residualPay : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)))
    (stepPay : Γ ⊢[PRAAx] le (stepSizeCost e d) F)
    (gaussianPay : Γ ⊢[PRAAx] le (candidateCost t L e b₀ c d) F)
    (gaussianClock : Γ ⊢[PRAAx] le (candidateClockCost t L F) (unit p))
    (anchor : Γ ⊢[PRAAx] bounded Z L one) (anchorCode : Γ ⊢[PRAAx] canonical Z)
    (rows : Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ a C E N c d)
    (initial : Γ ⊢[PRAAx] distanceBounded (mass p R zero (b₀*F) a C E N c d) Z V (F*unit t)) :
    Γ ⊢[PRAAx] distanceBounded (mass p R (e*i) (b₀*F) a C E N c d)
      (gaussian p (e*i) (b₀*F) c d Z) (V+two*i) (F*unit t) := by
  have steps : Γ ⊢[PRAAx] meshSteps F p R e (b₀*F) a C E N c d Z one one (F*unit t) := by
    ipra_enter [hi] with [hR, hb₀, hF, he, ha, hE, hN, hc, hd, width, phaseCap, phaseStep, meshPay, clockPay,
      residualPay, stepPay, gaussianPay, gaussianClock, anchor, rows]
      using [meshSteps, subst_spatialResiduals, GaussianFourierFrequencyErrorBudget.subst_frequencyCost,
        GaussianFourierFrequencyErrorBudget.subst_frequencyClockCost, GaussianFourierFrequencyErrorBudget.subst_residualCost,
        GaussianFourierCandidateErrorBudget.subst_candidateCost, GaussianFourierCandidateErrorBudget.subst_candidateClockCost,
        GaussianFourierCandidateErrorBudget.subst_stepSizeCost, unit, pw, subst_ap2, one, two]
    let sh (u : PTm n) := Syn.shift u
    exact mesh_row (sh t) (sh s) (sh p) (sh R) (sh F) (var 0) (sh e) (sh b₀) (sh a) (sh C) (sh E) (sh N)
      (sh c) (sh d) (sh T) (sh Z) (sh L) hR hb₀ hF he ha hE hN hc hd hi width phaseCap phaseStep meshPay
      clockPay residualPay stepPay gaussianPay gaussianClock anchor rows
  exact GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (finite_fourier_frequency_prefix F i p R e (b₀*F) a C E N c d Z V one one (F*unit t)
      hi (positive_product _ _ hb₀ hF) hc anchorCode (positive_product _ _ hF (unit_positive t)) initial steps)

theorem funded_fourier_mesh (t s p R F e b₀ a C E N c d T Z L V : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (he : Γ ⊢[PRAAx] le one e) (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (width : Γ ⊢[PRAAx] le (a+C) (E*T))
    (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀)) (phaseStep : Γ ⊢[PRAAx] le (e*T) F)
    (meshPay : Γ ⊢[PRAAx] le (frequencyCost t R e T) F)
    (clockPay : Γ ⊢[PRAAx] le (frequencyClockCost t R F T) (unit p))
    (residualPay : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)))
    (stepPay : Γ ⊢[PRAAx] le (stepSizeCost e d) F)
    (gaussianPay : Γ ⊢[PRAAx] le (candidateCost t L e b₀ c d) F)
    (gaussianClock : Γ ⊢[PRAAx] le (candidateClockCost t L F) (unit p))
    (anchor : Γ ⊢[PRAAx] bounded Z L one) (anchorCode : Γ ⊢[PRAAx] canonical Z)
    (rows : Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ a C E N c d)
    (initial : Γ ⊢[PRAAx] distanceBounded (mass p R zero (b₀*F) a C E N c d) Z V (F*unit t)) :
    Γ ⊢[PRAAx] distanceBounded (mass p R (e*F) (b₀*F) a C E N c d)
      (gaussian p (e*F) (b₀*F) c d Z) (V+two*F) (F*unit t) :=
  funded_fourier_prefix t s p R F F e b₀ a C E N c d T Z L V (le_refl F) hR hb₀ hF he ha hE hN hc hd
    width phaseCap phaseStep meshPay clockPay residualPay stepPay gaussianPay gaussianClock anchor anchorCode rows initial

/-- Normalize against the literal zero-frequency mass from this same
spatial grid. It supplies the exact initial observation. -/
theorem funded_fourier_prefix_zero_anchor (t s p R F i e b₀ a C E N c d T : PTm n)
    (hi : Γ ⊢[PRAAx] le i F) (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (he : Γ ⊢[PRAAx] le one e) (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (width : Γ ⊢[PRAAx] le (a+C) (E*T))
    (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀)) (phaseStep : Γ ⊢[PRAAx] le (e*T) F)
    (meshPay : Γ ⊢[PRAAx] le (frequencyCost t R e T) F)
    (clockPay : Γ ⊢[PRAAx] le (frequencyClockCost t R F T) (unit p))
    (residualPay : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)))
    (stepPay : Γ ⊢[PRAAx] le (stepSizeCost e d) F)
    (gaussianPay : Γ ⊢[PRAAx] le (candidateCost t (num 18*T) e b₀ c d) F)
    (gaussianClock : Γ ⊢[PRAAx] le (candidateClockCost t (num 18*T) F) (unit p))
    (rows : Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ a C E N c d) :
    let b := b₀*F
    let Z := mass p R zero b a C E N c d
    Γ ⊢[PRAAx] distanceBounded (mass p R (e*i) b a C E N c d) (gaussian p (e*i) b c d Z) two (unit t) := by
  intro b Z
  have hb := positive_product (Γ := Γ) b₀ F hb₀ hF
  have hU := unit_positive (Γ := Γ) t
  have hW := positive_product (Γ := Γ) F (unit t) hF hU
  have zeroPhase : Γ ⊢[PRAAx] le (zero*(a+C)) (R*(b*E)) :=
    le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)
  have cap : Γ ⊢[PRAAx] le C (T*E) := le_congr (.eqRefl _) (mul_comm E T) (le_trans (le_add_left C a) width)
  have anchor := mass_bound p R zero b a C E N c d T hR hb ha hE hN hc hd zeroPhase cap
  have zc : Γ ⊢[PRAAx] canonical Z := qadd_canonical _ _
  have initial := GaussianRationalPowerDifference.distance_refl_zero Z (F*unit t) hW
  have near := funded_fourier_prefix t s p R F i e b₀ a C E N c d T Z (num 18*T) zero
    hi hR hb₀ hF he ha hE hN hc hd width phaseCap phaseStep meshPay clockPay residualPay stepPay
    gaussianPay gaussianClock anchor zc rows initial
  have compare : Γ ⊢[PRAAx] le ((zero+two*i)*unit t) (two*(F*unit t)) := by
    ipra_le (2*Groth.ι (Q.mk Γ (unit t)))*sl hi
  exact distance_radius_mono _ _ _ _ _ _ hW hU compare near

theorem funded_fourier_mesh_zero_anchor (t s p R F e b₀ a C E N c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (he : Γ ⊢[PRAAx] le one e) (ha : Γ ⊢[PRAAx] le one a) (hE : Γ ⊢[PRAAx] le one E)
    (hN : Γ ⊢[PRAAx] le one N) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (width : Γ ⊢[PRAAx] le (a+C) (E*T))
    (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀)) (phaseStep : Γ ⊢[PRAAx] le (e*T) F)
    (meshPay : Γ ⊢[PRAAx] le (frequencyCost t R e T) F)
    (clockPay : Γ ⊢[PRAAx] le (frequencyClockCost t R F T) (unit p))
    (residualPay : Γ ⊢[PRAAx] le (residualCost t e d) (b₀*((two*c)*unit s)))
    (stepPay : Γ ⊢[PRAAx] le (stepSizeCost e d) F)
    (gaussianPay : Γ ⊢[PRAAx] le (candidateCost t (num 18*T) e b₀ c d) F)
    (gaussianClock : Γ ⊢[PRAAx] le (candidateClockCost t (num 18*T) F) (unit p))
    (rows : Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ a C E N c d) :
    let b := b₀*F
    let Z := mass p R zero b a C E N c d
    Γ ⊢[PRAAx] distanceBounded (mass p R (e*F) b a C E N c d) (gaussian p (e*F) b c d Z) two (unit t) :=
  funded_fourier_prefix_zero_anchor t s p R F F e b₀ a C E N c d T (le_refl F) hR hb₀ hF he ha hE hN hc hd
    width phaseCap phaseStep meshPay clockPay residualPay stepPay gaussianPay gaussianClock rows

#print axioms funded_fourier_prefix_zero_anchor

#print axioms funded_fourier_mesh_zero_anchor

#print axioms funded_fourier_mesh

end LeanProofs.IPRA.Analysis.GaussianFourierFundedMesh

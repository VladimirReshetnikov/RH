import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonMellinRightSlice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightGammaChart

/-! Compare the computed ordinary right grid and its Möbius suffix with
the matching full and sliced polynomials from the shared Mellin table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightMeshPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianEulerIntegrandName (coefficient_bound)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaCommonMellinChart (logCap common_log_paid)
open TwistThetaCommonMellinPolynomialGrid (originPolynomial origin_polynomial_distance)
open TwistThetaCommonMellinPolynomialSlices (originPolynomialSlice)
open TwistThetaCommonMellinRightSlice (right_slice_distance)
open TwistThetaGammaStripChart (radius)
open TwistThetaMellinAffinePower (centered)
open TwistThetaOrdinaryRightGammaChart (phaseShift phase_shift_real phase_source)
open TwistThetaOrdinaryAmplitudes (plainBody mobiusBody plain_unit_amplitudes mobius_unit_amplitudes)
open TwistThetaOriginBound (theta_origin_bound)
open TwistThetaOriginalTruncation (thetaSum subst_thetaSum)
open TwistThetaRightMollifierCut (mollifierGrid)
open TwistThetaRightOriginGrid (originGrid)
open TwistThetaRightPhase (gridPhase gridData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem theta_caps (f : PTm 2) (H C d V j p x z : PTm n)
    (hC : Γ ⊢[PRAAx] le one C) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (amps : Γ ⊢[PRAAx] unitAmplitudes f C x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      bounded (thetaSum f (Syn.shift C) (succ (Syn.shift d)) (succ (var 0)) (Syn.shift V)
        (Syn.shift j) (Syn.shift p) (Syn.shift x) (Syn.shift z))
        (Syn.shift (num 3*V)) one) := by
  ipra_enter [_hi] with [hC, hV, hj, amps] using [subst_unitAmplitudes]
  ipra_scope i sh Δ
  let A := num 3*sh V
  have hi : Δ ⊢[PRAAx] le one (succ i) := Common.one_le_succ i
  have pay : Δ ⊢[PRAAx] le (A*one) (A*succ i) := mul_le_mul_left A hi
  exact bounded_radius_mono _ _ _ _ _ hi (le_refl one) pay
    (theta_origin_bound f (sh C) (succ (sh d)) (succ i) (sh V) (sh j) (sh p) (sh x) (sh z)
      hC hi hV hj amps)

def sharedLogCap (S H V K t R : PTm n) : PTm n :=
  TwistThetaRightMellinPolynomial.logCap S V+logCap (S+H) V K t R

def originPolynomialError (T V : PTm n) : PTm n :=
  (T+one)*(num 7+num 10*(T+one))*(num 3*V)

set_option maxHeartbeats 450000 in
/-- Compare the complete and short-suffix native Mellin programs to the
matching stored polynomials, with the same clock and logarithm cap. -/
theorem polynomial_distance (f g : PTm 2) (d t z h D V K R S H T C j x r : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hV : Γ ⊢[PRAAx] le one V)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hC : Γ ⊢[PRAAx] le one C)
    (room : Γ ⊢[PRAAx] le (S+H) ((T+one)*V)) (hj : Γ ⊢[PRAAx] le j one)
    (ampF : Γ ⊢[PRAAx] unitAmplitudes f C x) (ampG : Γ ⊢[PRAAx] unitAmplitudes g C x) :
    let w := phaseShift D B
    let y := gridData r w D V
    let M := radius h+one
    let L := sharedLogCap S H V K t R
    let u := centered (shifted w D) D
    let e := originPolynomialError T V
    let F := originGrid f gridPhase (S+H) C (succ d) V j r x z y
    let G := mollifierGrid g gridPhase S H C (succ d) V j r x z y
    let Fp := evaluate (originPolynomial f (S+H) C d V j r x z M L r) u
    let Gp := evaluate (originPolynomialSlice g S H C d V j r x z M L r) u
    Γ ⊢[PRAAx] le (TwistThetaLeftMellinPolynomialGrid.logCap K t R) L ⋏
      distanceBounded F Fp e (unit r) ⋏ distanceBounded G Gp (e+e) (unit r) := by
  intro w y M L u e F G Fp Gp
  let T₁ := T+one
  let A := num 3*V
  have headRoom := le_trans (le_add_right S H) room
  have strip := phase_source h D one B hD (le_refl one) hB
  have disk := coefficient_bound (shifted w D) (radius h) D hD strip.andE₂.andE₂
  have real := phase_shift_real (Γ := Γ) D B
  have logs := common_log_paid (Γ := Γ) (S+H) V K t R
  have afterHead : Γ ⊢[PRAAx] le (logCap (S+H) V K t R) L := le_add_left _ _
  have fullLogs := le_trans logs.andE₁ afterHead
  have headLogs : Γ ⊢[PRAAx] le (TwistThetaRightMellinPolynomial.logCap S V) L := le_add_right _ _
  have plainCaps := theta_caps f (S+H) C d V j r x z hC hV hj ampF
  have mobFullCaps := theta_caps g (S+H) C d V j r x z hC hV hj ampG
  have mobHeadCaps := theta_caps g S C d V j r x z hC hV hj ampG
  ipra_split!
  · exact le_trans logs.andE₂ afterHead
  · have near := origin_polynomial_distance f (S+H) C d V j r x z r w D M L r T₁ A
      hD hV real disk fullLogs (le_refl r) room plainCaps
    exact near
  · have full := origin_polynomial_distance g (S+H) C d V j r x z r w D M L r T₁ A
      hD hV real disk fullLogs (le_refl r) room mobFullCaps
    have head := origin_polynomial_distance g S C d V j r x z r w D M L r T₁ A
      hD hV real disk headLogs (le_refl r) headRoom mobHeadCaps
    exact right_slice_distance g S H C d V j r x z r w D M L r e e (unit r)
      (unit_positive r) full head

theorem literal_polynomial_distance (d t z h D V K R S H T C r : PTm n) (B : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hV : Γ ⊢[PRAAx] le one V)
    (hB : Γ ⊢[PRAAx] le (zabs B) (h*D)) (hC : Γ ⊢[PRAAx] le one C)
    (room : Γ ⊢[PRAAx] le (S+H) ((T+one)*V)) :
    let w := phaseShift D B
    let y := gridData r w D V
    let M := radius h+one
    let L := sharedLogCap S H V K t R
    let u := centered (shifted w D) D
    let e := originPolynomialError T V
    let F := originGrid plainBody gridPhase (S+H) C (succ d) V one r zero z y
    let G := mollifierGrid mobiusBody gridPhase S H C (succ d) V one r zero z y
    let Fp := evaluate (originPolynomial plainBody (S+H) C d V one r zero z M L r) u
    let Gp := evaluate (originPolynomialSlice mobiusBody S H C d V one r zero z M L r) u
    Γ ⊢[PRAAx] le (TwistThetaLeftMellinPolynomialGrid.logCap K t R) L ⋏
      distanceBounded F Fp e (unit r) ⋏ distanceBounded G Gp (e+e) (unit r) :=
  polynomial_distance plainBody mobiusBody d t z h D V K R S H T C one zero r B hD hV hB hC room
    (le_refl one) (plain_unit_amplitudes C zero) (mobius_unit_amplitudes C zero)

#print axioms polynomial_distance
#print axioms literal_polynomial_distance

/-- Spend the remaining four units of the right-edge error budget when
replacing both literal finite factors by their stored polynomials. -/
theorem stored_product_estimate (F G Fp Mp gamma M A B t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hB : Γ ⊢[PRAAx] le one B)
    (full : Γ ⊢[PRAAx] bounded F (num 4) one)
    (mollifier : Γ ⊢[PRAAx] bounded Mp M one)
    (first : Γ ⊢[PRAAx] distanceBounded F Fp A B)
    (second : Γ ⊢[PRAAx] distanceBounded G Mp (A+A) B)
    (native : Γ ⊢[PRAAx] distanceBounded (qmul F G) (qmul gamma gamma) (num 21) t)
    (funding : Γ ⊢[PRAAx] le ((A*M+num 4*(A+A))*t) (num 4*B)) :
    Γ ⊢[PRAAx] distanceBounded (qmul Fp Mp) (qmul gamma gamma) (num 25) t := by
  have first' := distance_symmetric _ _ _ _ hB first
  have second' := distance_symmetric _ _ _ _ hB second
  have near := product_distance Fp F Mp G A (A+A) B M (num 4) hB first' second' mollifier full
  have paid := distance_radius_mono _ _ _ _ _ _ hB ht funding near
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ ht paid native)

#print axioms stored_product_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryRightMeshPolynomial

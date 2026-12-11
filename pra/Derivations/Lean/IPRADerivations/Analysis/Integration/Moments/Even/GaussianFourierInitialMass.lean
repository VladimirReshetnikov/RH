import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianEvenMomentWholeLine
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFrequencyRecurrence
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierZeroFrequency

/-! Identify the zero-frequency recurrence input by the original
whole-line Gaussian quadrature, allowing arbitrary positive refinement
and any higher shared observation clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierInitialMass

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone mesh_cost mesh_positive precision_lower quadrature quadrature_budget
  quadrature_refinement)
open GaussianEulerPositiveScalingIntegrand (fixedData)
open GaussianEulerQuadraticCutoffGeometry (exact_right_endpoint original_interval_source)
open GaussianEulerQuadraticKernelCompactName (evaluatorF lipschitz sampled_modulus)
open GaussianFourierFrequencyRecurrence (mass)
open GaussianFourierMomentCommonGrid (symmetric_grid_common_moment)
open GaussianFourierZeroFrequency (zero_frequency_half)
open GaussianGammaHalfIntegerDomain (argument radius quadratic_source)
open GaussianNameArithmetic (sum_distance)
open GaussianNamedInverseRate (rateDenominator)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- Zero-frequency Fourier observations agree with the two original
quadratic half-line quadratures, with just the common-clock error. -/
theorem common_grid_initial_mass (s p R b a C E N c d T : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N)
    (source : Γ ⊢[PRAAx] GaussianEvenMomentSymmetricGrid.source a C E T c d)
    (budget : Γ ⊢[PRAAx] le (num 4*T*unit s) (unit p)) :
    let q := quadrature evaluatorF p N a C E (fixedData (argument zero) two c d)
    Γ ⊢[PRAAx] distanceBounded (mass p R zero b a C E N c d) (qadd q q) two (unit s) := by
  intro q
  let A := mass p R zero b a C E N c d
  let B := GaussianEvenMomentSymmetricGrid.symmetricGrid p N a C E zero c d
  let P := unit p
  let S := unit s
  let J := E*P
  have hE := source.andE₁.andE₁
  have width := le_trans (le_add_left C a) source.andE₁.andE₂.andE₂
  have hP := unit_positive (Γ := Γ) p
  have hS := unit_positive (Γ := Γ) s
  have hJ := positive_product (Γ := Γ) E P hE hP
  have retime := symmetric_grid_common_moment p zero N a C E c d T hN hE source.andE₁.andE₂.andE₂
  have hA := qadd_congr (zero_frequency_half false p R b a C E N c d hb hE hN)
    (zero_frequency_half true p R b a C E N c d hb hE hN)
  have power : Γ ⊢[PRAAx] pw T (two*zero) ≐ one := by
    refine (show Γ ⊢[PRAAx] pw T (two*zero) ≐ pw T zero by
      ipra_congr (pw (var 0) (var 1) : PTm 2) with [.eqRefl T, mul_zero two]).eqTrans (pw_zero T)
  have ra : Γ ⊢[PRAAx] distanceBounded B A (num 4*C) J :=
    distance_congr (.eqRefl B) hA.eqSymm
      ((congrMul (.eqRefl two) (congrMul (.eqRefl C) (congrMul (.eqRefl two) power))).eqTrans (by ipra_ring))
      (.eqRefl J) retime
  have clockBudget : Γ ⊢[PRAAx] le ((num 4*C)*unit s) (one*(E*unit p)) := by
    ipra_le 4*(𝔞 (unit s))*sl width + (𝔞 E)*sl budget
  have left := distance_radius_mono _ _ _ _ _ _ hJ hS clockBudget (distance_symmetric _ _ _ _ hJ ra)
  let w := quadrature (GaussianEvenMomentSymmetricGrid.evaluatorF false) p N a C E
    (GaussianEvenMomentSymmetricGrid.momentData zero c d)
  have comp := GaussianEvenMomentSymmetricGrid.original_grid_distance p p N a C E T zero c d source hN
  have hPP := positive_product (Γ := Γ) P P hP hP
  have den := positive_product (Γ := Γ) E (P*P) hE hPP
  have compactHalf : Γ ⊢[PRAAx] le ((C*(P+P))*(two*S)) (one*(E*(P*P))) := by
    ipra_le 4*(𝔞 P)*(𝔞 S)*sl width + (𝔞 E)*(𝔞 P)*sl budget
  have twiceS := positive_product (Γ := Γ) two S Common.one_le_two hS
  have half : Γ ⊢[PRAAx] distanceBounded q w one (two*S) :=
    distance_radius_mono _ _ _ _ _ _ den twiceS compactHalf comp
  have twice := sum_distance q w q w one one (two*S) twiceS half half
  have right' : Γ ⊢[PRAAx] distanceBounded B (qadd q q) one S :=
    distance_radius_mono _ _ _ _ _ _ twiceS hS (by ipra_le 0)
      (distance_congr (GaussianEvenMomentSymmetricGrid.symmetric_grid_at p N a C E zero c d).eqSymm
        (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_symmetric _ _ _ _ twiceS twice))
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same A B (qadd q q) one one S hS left right')

/-- Refine the original cofinal whole-line panels by an arbitrary
positive factor and use any clock beyond the original query. -/
theorem original_whole_grid_initial_mass (s p R b refinement c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hr : Γ ⊢[PRAAx] le one refinement)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (later : Γ ⊢[PRAAx] le (GaussianEvenMomentWholeLine.query s zero c d) p) :
    let C := GaussianEvenMomentWholeLine.span s zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator s zero c d
    let M := GaussianEvenMomentWholeLine.count s zero c d
    let A := ap2 GaussianEvenMomentIntegral.nameF s (GaussianEvenMomentIntegral.data zero c d)
    Γ ⊢[PRAAx] distanceBounded (mass p R zero b one C E (refinement*M) c d) (qadd A A) (num 8) (unit s) := by
  intro C E M A
  let j := GaussianEvenMomentIntegral.cutoff s zero c d
  let T := GaussianEvenMomentWholeLine.upperEndpoint s zero c d
  let q := GaussianEvenMomentWholeLine.query s zero c d
  let L := lipschitz (radius zero) E T c d
  let x := fixedData (argument zero) two c d
  let F : PR 3 := evaluatorF
  let P := unit p
  let Q := unit q
  let S := unit s
  let C₀ := unit (succ s+num 6)
  let f := quadrature F p (refinement*M) one C E x
  let g := quadrature F q M one C E x
  have hE : Γ ⊢[PRAAx] le one E := GaussianGammaIntegralCutoffs.eta_den_positive j two (radius zero)
  have hM : Γ ⊢[PRAAx] le one M := mesh_positive (succ s) L T
  have equal : Γ ⊢[PRAAx] one+C ≐ E*T := exact_right_endpoint j two (radius zero) d hd
  have cap : Γ ⊢[PRAAx] le (one+C) (E*T) := le_congr equal.eqSymm (.eqRefl _) (le_refl _)
  have width := le_trans (le_add_left C one) cap
  have hS := unit_positive (Γ := Γ) s
  have hQ := unit_positive (Γ := Γ) q
  have hP := unit_positive (Γ := Γ) p
  have hC₀ := unit_positive (Γ := Γ) (succ s+num 6)
  have base : Γ ⊢[PRAAx] le (num 4*S) C₀ := by
    have fact : Γ ⊢[PRAAx] C₀ ≐ S*unit (num 7) := by
      change Γ ⊢[PRAAx] unit (succ s+num 6) ≐ S*unit (num 7)
      exact (show Γ ⊢[PRAAx] unit (succ s+num 6) ≐ unit (s+num 7) by
        ipra_congr (unit (var 0) : PTm 1) with [by ipra_ring] using [unit]).eqTrans (pw_add two s (num 7))
    exact le_congr (mul_comm S (num 4)) fact.eqSymm
      (mul_le_mul_left S (le_trans (show Γ ⊢[PRAAx] le (num 4 : PTm n) (succ (num 7)) by ipra_le 4)
        (RationalClosure.succ_le_two_pow (num 7))))
  have fundQ : Γ ⊢[PRAAx] le (C₀*T) Q := precision_lower (succ s) T
  have fundP := le_trans fundQ (dyadic_monotone q p later)
  have paid : Γ ⊢[PRAAx] le (num 4*T*S) P :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right T base)) fundP
  have compactSource : Γ ⊢[PRAAx] GaussianEvenMomentSymmetricGrid.source one C E T c d :=
    .andI (.andI hE (.andI (le_refl one) cap)) (.andI hc hd)
  have first := common_grid_initial_mass s p R b one C E (refinement*M) c d T hb
    (positive_product _ _ hr hM) compactSource paid
  have source := original_interval_source j (argument zero) (radius zero) two two c d (quadratic_source zero c d hc hd)
  have modulus := sampled_modulus (argument zero) (radius zero) two c d one C E T (.andI source (.andI hc hd))
  have refined := quadrature_refinement F p q M refinement one C E L x (le_refl one) hE hM hr modulus
  have den : Γ ⊢[PRAAx] le one (E*rateDenominator (E*M) p q) :=
    le_congr (.eqRefl _) (by unfold rateDenominator; ipra_ring)
      (positive_product _ _ hE (positive_product _ _ (positive_product _ _ hE hM) (positive_product _ _ hP hQ)))
  have pay := quadrature_budget C E L M P Q C₀ T width (mesh_cost (succ s) L T) fundP fundQ
  have single : Γ ⊢[PRAAx] distanceBounded f g (num 3) S := by
    have raw : Γ ⊢[PRAAx] distanceBounded f g (num 3) C₀ :=
      distance_radius_mono _ _ _ _ _ _ den hC₀ pay refined
    have grow : Γ ⊢[PRAAx] le S C₀ :=
      le_trans (le_congr (Common.mul_one_right S) (mul_comm S (num 4))
        (mul_le_mul_left S (show Γ ⊢[PRAAx] le one (num 4 : PTm n) by ipra_le 3))) base
    exact distance_radius_mono _ _ _ _ _ _ hC₀ hS (mul_le_mul_left (num 3) grow) raw
  have hA : Γ ⊢[PRAAx] A ≐ g := GaussianEvenMomentIntegral.actual_quadrature s zero c d
  have last : Γ ⊢[PRAAx] distanceBounded (qadd f f) (qadd A A) (num 6) S := distance_congr (.eqRefl _) (qadd_congr hA.eqSymm hA.eqSymm) (by ipra_ring) (.eqRefl _)
    (sum_distance f g f g (num 3) (num 3) S hS single single)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ two (num 6) S hS first last)

#print axioms common_grid_initial_mass
#print axioms original_whole_grid_initial_mass

end LeanProofs.IPRA.Analysis.GaussianFourierInitialMass

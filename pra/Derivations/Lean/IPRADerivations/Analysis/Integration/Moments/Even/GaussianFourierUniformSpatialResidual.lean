import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierFundedMesh
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierMomentRelation

/-! On one fixed spatial grid, the integration-by-parts budget at the
largest frequency suffices simultaneously at every preceding node. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierUniformSpatialResidual

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianCyclicExponentialSamples (sampleBound)
open GaussianEulerIntegrandName (decayPoint)
open GaussianFourierFrequencyRecurrence (mass moment)
open GaussianFourierFundedMesh (spatialResiduals)
open GaussianFourierGridRate (curvature intercept panels rounding)
open GaussianFourierMomentRelation (funded_fourier_moment_relation)
open GaussianFourierPhasePoint (point)
open GaussianNameRingLaws (three)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- Higher frequency numerators only increase the spatial cell cost. -/
theorem curvature_mono (R k K b a C E c d : PTm n) (hk : Γ ⊢[PRAAx] le k K) :
    Γ ⊢[PRAAx] le (curvature R k b a C E c d) (curvature R K b a C E c d) := by
  let D := d*(E*E)
  let H := b*E
  let S := sampleBound R
  let M := intercept a C
  let G := (three*(c*M*(c*M))+three*c*D)*(C*C)
  have linear := mul_le_mul_right C hk
  have square := Common.mul_le_mul linear linear
  change Γ ⊢[PRAAx] le (G*(H*H)*S+num 6*(S*((k*C)*(k*C))*(D*D))+((two+one)*S)*((c*M*C)*(k*C))*(D*H))
    (G*(H*H)*S+num 6*(S*((K*C)*(K*C))*(D*D))+((two+one)*S)*((c*M*C)*(K*C))*(D*H))
  ipra_le 6*(𝔞 S)*(𝔞 D)^2*sl square + 3*(𝔞 S)*(𝔞 c)*(𝔞 M)*(𝔞 C)*(𝔞 D)*(𝔞 H)*sl linear

/-- The funded spatial grid gives the same moment residual at every
frequency node, including the final endpoint. -/
theorem funded_spatial_residual_at_ratio (s p R F i e b₀ C E N c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le i F)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀))
    (left : Γ ⊢[PRAAx] le (num 18*e*unit (s+num 3)) (b₀*E))
    (right : Γ ⊢[PRAAx] le (num 6*d*unit (s+num 3)) T)
    (mesh : Γ ⊢[PRAAx] le (panels (s+num 3) R (e*F) (b₀*F) one C E c d) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ (s+num 3))) (unit p))
    (outerClock : Γ ⊢[PRAAx] le (num 12*(d*((E*N)*(E*N)))*unit (s+num 3)) (unit p)) :
    let k := e*i
    let b := b₀*F
    Γ ⊢[PRAAx] bounded
      (qadd (qmul (point false k b) (mass p R k b one C E N c d))
        (qmul (decayPoint (two*c) d) (moment p R k b one C E N c d))) one (unit s) := by
  intro k b
  let t := s+num 3
  let B := E*N
  let D := d*(B*B)
  let X := (one+C)*N
  let Y := c*(X*X)
  let U := unit t
  let K := e*F
  let Q := c*(C*intercept one C)
  let V := curvature R K b one C E c d
  have hb := positive_product (Γ := Γ) b₀ F hb₀ hF
  have hU := unit_positive (Γ := Γ) t
  have hk : Γ ⊢[PRAAx] le k K := mul_le_mul_left e hi
  have radius : Γ ⊢[PRAAx] le (k*(one+C)) (R*(b*E)) := by
    have high := mul_le_mul_right (F*E) phaseCap
    have eq : Γ ⊢[PRAAx] (e*T)*(F*E) ≐ K*(one+C) :=
      (show Γ ⊢[PRAAx] (e*T)*(F*E) ≐ K*(E*T) by unfold K; ipra_ring).eqTrans
        (congrMul (.eqRefl K) endpoint.eqSymm)
    exact le_trans (mul_le_mul_right (one+C) hk) (le_congr eq (by unfold b; ipra_ring) high)
  have panelCost : Γ ⊢[PRAAx] le ((Q+K*C+V)*unit (succ t)) N := le_trans (le_add_left _ one) mesh
  have fitQ : Γ ⊢[PRAAx] le Q N :=
    le_trans (le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q (unit_positive (succ t))))
      (le_trans (mul_le_mul_right _ (le_trans (le_add_right Q (K*C)) (le_add_right _ V))) panelCost)
  have fitK : Γ ⊢[PRAAx] le (K*C) N :=
    le_trans (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (K*C) (unit_positive (succ t))))
      (le_trans (mul_le_mul_right _ (le_trans (le_add_left (K*C) Q) (le_add_right _ V))) panelCost)
  have fitMesh : Γ ⊢[PRAAx] le (curvature R k b one C E c d*unit (succ t)) N :=
    le_trans (mul_le_mul_right _ (curvature_mono R k K b one C E c d hk))
      (le_trans (mul_le_mul_right _ (le_add_left V (Q+K*C))) panelCost)
  have small : Γ ⊢[PRAAx] le (c*(C*(intercept one C*N))) D := by
    have base := positive_product (Γ := Γ) d (E*E) hd (positive_product _ _ hE hE)
    exact le_trans (le_congr (by unfold Q; ipra_ring) (.eqRefl _) (mul_le_mul_right N fitQ))
      (le_congr (one_mul (N*N)) (by unfold D B; ipra_ring) (mul_le_mul_right (N*N) base))
  have phaseSmall : Γ ⊢[PRAAx] le (k*C) (b*B) :=
    le_trans (le_trans (mul_le_mul_right C hk) fitK)
      (le_congr (one_mul N) (by unfold B b; ipra_ring) (mul_le_mul_right N (positive_product _ _ hb hE)))
  have inner : Γ ⊢[PRAAx] le ((num 18*(k*one))*U) (b*E) := by
    have first := mul_le_mul_right U (mul_le_mul_left (num 18) hk)
    have second := mul_le_mul_right F left
    change Γ ⊢[PRAAx] le ((num 18*(k*one))*U) (b*E)
    unfold K U t at first
    unfold U t b
    ipra_le sl first + sl second
  have y : Γ ⊢[PRAAx] X ≐ T*B :=
    (congrMul endpoint (.eqRefl N)).eqTrans (by unfold B; ipra_ring)
  have hT : Γ ⊢[PRAAx] le one T := le_trans
    (positive_product _ _ (positive_product _ _ (show Γ ⊢[PRAAx] le one (num 6 : PTm n) by ipra_le 5) hd) hU) right
  have fitOuter : Γ ⊢[PRAAx] le (num 6*D*U) Y := by
    have first := mul_le_mul_right (B*B) right
    have twice := mul_le_mul_left T hT
    have second := mul_le_mul_right (B*B) twice
    have third := mul_le_mul_right (X*X) hc
    have middle : Γ ⊢[PRAAx] (T*(B*B))*T ≐ X*X :=
      (by ipra_ring : Γ ⊢[PRAAx] (T*(B*B))*T ≐ (T*B)*(T*B)).eqTrans (congrMul y.eqSymm y.eqSymm)
    have eq : Γ ⊢[PRAAx] (T*T)*(B*B) ≐ X*X := (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (T*(B*B))*T).eqTrans middle
    have live : Γ ⊢[PRAAx] le (num 6*D*U) (T*(B*B)) := le_congr (by unfold D U t; ipra_ring) (.eqRefl _) first
    exact le_trans live (le_trans (le_congr (by ipra_ring) eq second)
      (le_congr (one_mul _) (.eqRefl Y) third))
  have outer : Γ ⊢[PRAAx] le ((num 3*D*(unit p+two*Y))*U) (Y*unit p) := by
    apply mul_le_cancel (d' := one)
    have first := mul_le_mul_right (unit p) fitOuter
    have sample : Γ ⊢[PRAAx] le (num 12*D*U) (unit p) := outerClock
    have second := mul_le_mul_left Y sample
    change Γ ⊢[PRAAx] le (two*((num 3*D*(unit p+two*Y))*U)) (two*(Y*unit p))
    ipra_le sl first + sl second
  have raw := funded_fourier_moment_relation t p R k b one C E N c d
    hR hb (le_refl one) hC hE hN hc hd radius small phaseSmall fitMesh clock inner outer
  have scale : Γ ⊢[PRAAx] U ≐ num 8*unit s :=
    (pw_add two s (num 3)).eqTrans ((congrMul (.eqRefl _) (pw_numeral 2 3)).eqTrans (mul_comm _ _))
  have pay : Γ ⊢[PRAAx] le (num 5*unit s) (one*U) :=
    le_congr (.eqRefl _) (scale.eqSymm.eqTrans (one_mul _).eqSymm) (mul_le_mul_right _ (by ipra_le 3))
  exact bounded_radius_mono _ _ _ _ _ hU (unit_positive s) pay raw

ipra_subst panels [curvature, intercept, sampleBound, unit, pw, subst_ap2, PTm.subst_num,
  three, one, two, PTm.subst_succ, PTm.subst_zero]
ipra_subst rounding [sampleBound, PTm.subst_num, pw, subst_ap2]

/-- A fixed well-funded spatial grid realizes the moment identity at
every frequency needed by the comparison mesh. -/
theorem funded_spatial_residuals_ratio (s p R F e b₀ C E N c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀))
    (left : Γ ⊢[PRAAx] le (num 18*e*unit (s+num 3)) (b₀*E))
    (right : Γ ⊢[PRAAx] le (num 6*d*unit (s+num 3)) T)
    (mesh : Γ ⊢[PRAAx] le (panels (s+num 3) R (e*F) (b₀*F) one C E c d) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ (s+num 3))) (unit p))
    (outerClock : Γ ⊢[PRAAx] le (num 12*(d*((E*N)*(E*N)))*unit (s+num 3)) (unit p)) :
    Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ one C E N c d := by
  ipra_enter [hi] with [hR, hb₀, hF, hC, hE, hN, hc, hd, endpoint, phaseCap, left, right, mesh, clock, outerClock]
    using [spatialResiduals, subst_panels, subst_rounding, unit, pw, subst_ap2, one, two]
  let sh (u : PTm n) := Syn.shift u
  exact funded_spatial_residual_at_ratio (sh s) (sh p) (sh R) (sh F) (var 0) (sh e) (sh b₀) (sh C) (sh E) (sh N) (sh c) (sh d)
    (sh T) hR hb₀ hF hC hE hN hc hd (le_of_lt hi) endpoint phaseCap left right mesh clock outerClock

theorem funded_spatial_residuals (s p R F e b₀ C E N c d T : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hb₀ : Γ ⊢[PRAAx] le one b₀) (hF : Γ ⊢[PRAAx] le one F)
    (hC : Γ ⊢[PRAAx] le one C) (hE : Γ ⊢[PRAAx] le one E) (hN : Γ ⊢[PRAAx] le one N)
    (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (endpoint : Γ ⊢[PRAAx] one+C ≐ E*T) (phaseCap : Γ ⊢[PRAAx] le (e*T) (R*b₀))
    (left : Γ ⊢[PRAAx] le (num 18*e*unit (s+num 3)) E)
    (right : Γ ⊢[PRAAx] le (num 6*d*unit (s+num 3)) T)
    (mesh : Γ ⊢[PRAAx] le (panels (s+num 3) R (e*F) (b₀*F) one C E c d) N)
    (clock : Γ ⊢[PRAAx] le (rounding R*N*unit (succ (s+num 3))) (unit p))
    (outerClock : Γ ⊢[PRAAx] le (num 12*(d*((E*N)*(E*N)))*unit (s+num 3)) (unit p)) :
    Γ ⊢[PRAAx] spatialResiduals s F p R e b₀ one C E N c d :=
  funded_spatial_residuals_ratio s p R F e b₀ C E N c d T hR hb₀ hF hC hE hN hc hd endpoint phaseCap
    (le_trans left (le_congr (one_mul E) (.eqRefl _) (mul_le_mul_right E hb₀))) right mesh clock outerClock

#print axioms funded_spatial_residuals_ratio

#print axioms funded_spatial_residuals

end LeanProofs.IPRA.Analysis.GaussianFourierUniformSpatialResidual

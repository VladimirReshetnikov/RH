import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDilatedQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightRefinement
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics

/-! Read an actual dilated time suffix at common integrand clocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedSuffixAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_symmetric distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaRightCompactVariation (cellError cellErrorDenominator)
open TwistThetaRightDilatedCell (imageClock weightClock)
open TwistThetaRightDilatedCommonClock (timeCell)
open TwistThetaRightDilatedQuadrature (dilatedBody time_at)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedData subst_namedData)
open TwistThetaRightPhase (rawPhase subst_rawPhase)
open TwistThetaRightRefinement (meshValue meshData subst_meshData meshBody mesh_at suffix right_suffix_refinement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem retime_cell (i k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] distanceBounded (timeCell i k V j p z r w B)
      (qmul (radiusPoint (succ k) V) (meshValue i (succ k) V j p z r (shifted w B) B))
      (succ k*two) (V*unit r) := by
  let K := succ k
  let a := succ i
  let s := shifted w B
  let c := imageClock r s B a V K
  let l := weightClock c s B (a*K) V K
  let g := sample (K*a) V j z p
  let m := radiusPoint K V
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hU := unit_positive (Γ := Γ) r
  have src : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source s B (a*K) V :=
    .andI hB (.andI (positive_product _ _ ha hK) hV)
  have clock₁ : Γ ⊢[PRAAx] le r c := le_add_right _ _
  have clock₂ : Γ ⊢[PRAAx] le c l := le_add_right _ _
  have late := point_at_later powerF (powerData s B (a*K) V) r l
    (power_regular s B (a*K) V src) (le_trans clock₁ clock₂)
  have gauss := (sample_bounds (K*a) V j z p (positive_product _ _ hK ha) hV hj).andE₁
  have moved := GaussianRationalRoundedPower.multiply_distance_bound g _ _ _ _ hU gauss late
  have scaled := distance_mul_left hV hU (radius_bounded K V hV) moved
  have atTime : Γ ⊢[PRAAx] rawPhase r s B (a*K) V ≐ rawPhase r s B (K*a) V := by
    ipra_congr (rawPhase (var 0) (var 1) (var 2) (var 3) (var 4))
      with [.eqRefl r, .eqRefl s, .eqRefl B, mul_comm a K, .eqRefl V] using [subst_rawPhase]
  exact distance_congr ((qmul_congr (.eqRefl m) (qmul_commutative _ _)).eqTrans
    (qmul_associative _ _ _).eqSymm) (qmul_congr (.eqRefl m)
      ((qmul_commutative _ _).eqTrans (qmul_congr atTime (.eqRefl g)))) (.eqRefl _) (.eqRefl _) scaled

def actualSuffix (L H k V j p z r w B : PTm n) : PTm n :=
  sum (offB dilatedBody) H (pairT L (namedData k V j p z r w B))

/-- Retiming every time power in the actual finite suffix leaves the same
right endpoints, step, and Gaussian samples. -/
theorem suffix_at_common_clock (L H k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] distanceBounded (actualSuffix L H k V j p z r w B)
      (suffix (succ k) L H V j p z r (shifted w B) B) (H*(succ k*two)) (V*unit r) := by
  have hD := positive_product _ _ hV (unit_positive r)
  ipra_qsum_dist with [hB, hV, hj, hD]
    using [actualSuffix, suffix, subst_namedData, subst_meshData, subst_radiusPoint, subst_shifted, subst_unit]
  ipra_scope i sh _
  let I := sh L+i
  have near := retime_cell I (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B) hB hV hj
  exact distance_congr (time_at I (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm
    (qmul_congr (.eqRefl _) (mesh_at I (succ (sh k)) (sh V) (sh j) (sh p) (sh z) (sh r)
      (shifted (sh w) (sh B)) (sh B)).eqSymm) (.eqRefl _) (.eqRefl _) near


/-- Compare the actual dilated suffix to the fine mesh on the same compact
positive-time interval. The Gaussian clocks may differ across the two meshes. -/
theorem suffix_against_fine_mesh (L N k V j p q z r t w B R E T : PTm n)
    (hs : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted w B) R B E)
    (hN : Γ ⊢[PRAAx] le one N) (hV : Γ ⊢[PRAAx] le one V) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) (bottom : Γ ⊢[PRAAx] le V (E*succ (succ k*L)))
    (top : Γ ⊢[PRAAx] le (succ k*(L+N)) (T*V))
    (mesh : Γ ⊢[PRAAx] le (two*T*succ k*piBound z) V) :
    let K := succ k
    let D := cellErrorDenominator r t p q V
    let A := cellError r t p q R E T (T*V) K V z
    Γ ⊢[PRAAx] distanceBounded (actualSuffix L N k V j p z r w B)
      (suffix one (K*L) (K*N) V j q z t (shifted w B) B)
      ((N*(K*two))*D+((K*N)*A)*unit r) ((V*unit r)*D) := by
  intro K D A
  have hK : Γ ⊢[PRAAx] le one K := Common.one_le_succ k
  have hU : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _
    (GaussianNamedInverseRate.denominator_positive V r t hV)
    (GaussianNamedSmallPerturbationTransport.denominator_positive p q (V*V) (positive_product _ _ hV hV))
  have hFirst := positive_product _ _ hV hU
  have hSecond := positive_product _ _ hV hD
  have retime := suffix_at_common_clock L N k V j p z r w B hs.andE₁ hV hj
  have refineMesh := right_suffix_refinement K L N V j p q z r t (shifted w B) B R E T
    hs hK hN hV hT hj bottom top mesh
  have retimed := distance_radius_scale hFirst hD retime
  have den : Γ ⊢[PRAAx] (V*D)*unit r ≐ (V*unit r)*D := by ipra_ring
  have refined := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) den
    (distance_radius_scale hSecond hU (distance_symmetric _ _ _ _ hSecond refineMesh))
  exact distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hFirst hD) retimed refined

#print axioms retime_cell
#print axioms suffix_at_common_clock
#print axioms suffix_against_fine_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightDilatedSuffixAlignment

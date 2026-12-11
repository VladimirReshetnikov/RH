import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightNamedKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDilatedSuffixAlignment

/-! Dilation of the full named Mellin powers on the compact interval,
with a single literal complex reciprocal coefficient per column. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinDilation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactLogarithmBounds (domain)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianEulerCompactPowerMajorant (majorant original_power_observation)
open GaussianEulerExponentCompactBounds (source subst_source)
open GaussianEulerIntegrandName (powerF powerData power_regular)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNameEquivalence (point_at_later)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaRightDilatedCell (cell_dilation imageClock weightClock)
open TwistThetaRightDilatedCommonClock (coefficient timeCell)
open TwistThetaRightDilatedQuadrature (time_at)
open TwistThetaRightDilatedSuffixAlignment (actualSuffix)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightNamedKernel (namedCell namedBody namedData named_at subst_namedData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dilationError (k V R E T : PTm n) : PTm n :=
  (two+two*V)+(succ k*majorant R E T)*two

ipra_subst coefficient [TwistThetaRightPhase.subst_rawPhase, GaussianGammaEulerHeadShift.subst_shifted]
ipra_subst dilationError [GaussianEulerCompactPowerMajorant.majorant, GaussianEulerCompactPowerMajorant.exponentRadius,
  GaussianCompactLogarithmBounds.subst_radius]

/-- This coefficient is the original power at time (1/(k+1)) with
exponent (s), including its full signed complex phase. -/
theorem named_cell_dilation (i k V j p z r w B R E T : PTm n)
    (hs : Γ ⊢[PRAAx] source (shifted w B) R B E)
    (time : Γ ⊢[PRAAx] domain (succ i*succ k) V E T)
    (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] distanceBounded (namedCell i k V j p z r w B)
      (qmul (coefficient k r w B) (timeCell i k V j p z r w B))
      (dilationError k V R E T) (V*unit r) := by
  let a := succ i
  let K := succ k
  let s := shifted w B
  let c := imageClock r s B a V K
  let t := weightClock c s B (a*K) V K
  let v := TwistThetaRightPhase.rawPhase t s B (a*K) V
  let g := sample (K*a) V j z p
  let U := unit r
  let C := majorant R E T
  have hB := hs.andE₁
  have hV := time.andE₁.andE₂
  have hK := Common.one_le_succ (Γ := Γ) k
  have ha := Common.one_le_succ (Γ := Γ) i
  have hU := unit_positive (Γ := Γ) r
  have hD := positive_product V U hV hU
  have power := original_power_observation t s R B E T (a*K) V hs time
  have mesh := bounded_product_one_right hV (radius_bounded K V hV) power
  have gauss := (sample_bounds (K*a) V j z p (positive_product _ _ hK ha) hV hj).andE₁
  have integral := bound_congr (.eqRefl (timeCell i k V j p z r w B)) (Common.mul_one_right (K*C)) (.eqRefl V)
    (bounded_product_one_right hV mesh gauss)
  have reciprocal : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source (shifted s B) B one K :=
    .andI hB (.andI (le_refl one) hK)
  have late := point_at_later powerF (powerData (shifted s B) B one K) r c
    (power_regular (shifted s B) B one K reciprocal) (le_add_right _ _)
  have retime := distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left hV hU integral late)
  exact distance_triangle_same _ _ _ _ _ _ hD (cell_dilation i k V j p z r w B hB hV hj) retime

def namedSuffix (L H k V j p z r w B : PTm n) : PTm n :=
  sum (offB namedBody) H (pairT L (namedData k V j p z r w B))

/-- The compact portion of any original column can be written with the
same named complex (n^{-s}) factor outside its dilated finite sum. -/
theorem named_suffix_dilated (L H k V j p z r w B R E T : PTm n)
    (hs : Γ ⊢[PRAAx] source (shifted w B) R B E)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (lower : Γ ⊢[PRAAx] le V (E*(succ L*succ k)))
    (upper : Γ ⊢[PRAAx] le ((L+H)*succ k) (T*V)) :
    Γ ⊢[PRAAx] distanceBounded (namedSuffix L H k V j p z r w B)
      (qmul (coefficient k r w B) (actualSuffix L H k V j p z r w B))
      (H*dilationError k V R E T) (V*unit r) := by
  have hDen := positive_product V (unit r) hV (unit_positive r)
  ipra_qsum_dist [hi] with [hs, hV, hj, lower, upper, hDen]
    using [namedSuffix, actualSuffix, subst_coefficient, subst_namedData, subst_source,
      GaussianGammaEulerHeadShift.subst_shifted, subst_dilationError]
  ipra_scope i sh Δ
  let I := sh L+i
  let K := succ (sh k)
  let v := sh V
  have endStep : Δ ⊢[PRAAx] le (succ I) (sh L+sh H) :=
    le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ (le_refl _) hi)
  have lowerTime : Δ ⊢[PRAAx] le v (sh E*(succ I*K)) :=
    le_trans lower (mul_le_mul_left _ (mul_le_mul_right _
      (Common.succ_le_succ (le_add_right _ _))))
  have upperTime : Δ ⊢[PRAAx] le (succ I*K) (sh T*v) := le_trans (mul_le_mul_right K endStep) upper
  have time : Δ ⊢[PRAAx] domain (succ I*K) v (sh E) (sh T) :=
    .andI (.andI (positive_product _ _ (Common.one_le_succ I) (Common.one_le_succ (sh k))) hV)
      (.andI lowerTime upperTime)
  have near := named_cell_dilation I (sh k) v (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)
    (sh R) (sh E) (sh T) hs time hj
  exact distance_congr (named_at I (sh k) v (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm
    (qmul_congr (.eqRefl _) (time_at I (sh k) v (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm)
    (.eqRefl _) (.eqRefl _) near

#print axioms named_cell_dilation
#print axioms named_suffix_dilated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripMellinDilation

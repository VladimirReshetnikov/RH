import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightColumnTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightDilatedSuffixAlignment
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! The original normalized suffix after the change of Mellin variable. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightSuffixDilation

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_scale
  distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TwistThetaRightColumnTail (tail)
open TwistThetaRightDilatedCell (cell_dilation)
open TwistThetaRightDilatedCommonClock (coefficient coefficient_retime)
open TwistThetaRightDilatedQuadrature (time_at)
open TwistThetaRightDilatedSuffixAlignment (actualSuffix)
open TwistThetaRightNamedKernel (named_cell_distance subst_namedData)
open TwistThetaRightPhase (gridPhase gridData subst_gridData)
open TwistThetaRightTimeKernel (kernel_at subst_kernelData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_coefficient {m : ℕ} (σ : Fin n → PTm m) (k r w B : PTm n) :
    Syn.subst σ (coefficient k r w B) =
      coefficient (Syn.subst σ k) (Syn.subst σ r) (Syn.subst σ w) (Syn.subst σ B) := by
  simp only [coefficient, TwistThetaRightPhase.subst_rawPhase, GaussianGammaEulerHeadShift.subst_shifted,
    one, PTm.subst_succ, PTm.subst_zero]

def suffixError (L H k V : PTm n) : PTm n :=
  H*(two*V+num 10*(L+H)+(two+two*V)*V+(succ k*(two*V+num 11*((L+H)*succ k)))*two)

/-- The literal normalized time suffix has the same reciprocal factor
after dilation, with an explicit bound that pays all three clocks. -/
theorem native_suffix_dilated (L H k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (tail gridPhase L H k V j p z (gridData r w B V))
      (qmul (coefficient k r w B) (actualSuffix L H k V j p z r w B))
      (suffixError L H k V) ((V*V)*unit r) := by
  have d : Γ ⊢[PRAAx] le one ((V*V)*unit r) := by ipra_pos with [hV, unit_positive (Γ := Γ) r]
  unfold suffixError
  ipra_qsum_dist [hi] with [hB, hV, hj, hw, d]
    using [tail, actualSuffix, subst_coefficient, subst_namedData, subst_kernelData, subst_gridData, subst_re, subst_unit]
  ipra_scope i sh Δ
  let I := sh L+i
  let K := succ (sh k)
  let v := sh V
  let t := sh r
  let Q := sh L+sh H
  have hEnd : Δ ⊢[PRAAx] le (succ I) Q :=
    le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ (le_refl _) hi)
  have phase := named_cell_distance I (sh k) v (sh j) (sh p) (sh z) t (sh w) (sh B) hB hV hj hw
  have den₁ := positive_product _ _ hV (positive_product _ _ hV (unit_positive t))
  have phasePay : Δ ⊢[PRAAx] le (two*v+num 10*succ I) (two*v+num 10*Q) :=
    add_le_add₂ (le_refl _) (mul_le_mul_left _ hEnd)
  have first := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    ((mul_assoc v v (unit t)).eqSymm)
    (distance_radius_mono_same den₁ phasePay (distance_symmetric _ _ _ _ den₁ phase))
  have point := cell_dilation I (sh k) v (sh j) (sh p) (sh z) t (sh w) (sh B) hB hV hj
  have scaled := distance_radius_scale (positive_product _ _ hV (unit_positive t)) hV point
  have den₂ : Δ ⊢[PRAAx] (v*unit t)*v ≐ (v*v)*unit t := by ipra_ring
  have second := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) den₂ scaled
  have clock := coefficient_retime I (sh k) v (sh j) (sh p) (sh z) t (sh w) (sh B) hB hV hj hw
  have bound := mul_le_mul_right two (mul_le_mul_left K
    (add_le_add₂ (le_refl (two*v)) (mul_le_mul_left (num 11) (mul_le_mul_right K hEnd))))
  have third := distance_radius_mono_same d bound clock
  have near := distance_triangle_same _ _ _ _ _ _ d (distance_triangle_same _ _ _ _ _ _ d first second) third
  exact distance_congr (kernel_at gridPhase I (sh k) v (sh j) (sh p) (sh z) (gridData t (sh w) (sh B) v)).eqSymm
    (qmul_congr (.eqRefl _) (time_at I (sh k) v (sh j) (sh p) (sh z) t (sh w) (sh B)).eqSymm)
    (.eqRefl _) (.eqRefl _) near

#print axioms native_suffix_dilated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightSuffixDilation

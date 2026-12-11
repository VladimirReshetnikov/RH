import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightTimeKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGaussianBounds
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianReciprocalSquareInterval
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-! The finite time tail of one column of the native right-edge mesh. -/
set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightColumnTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open TwistThetaGaussianParityVariation (sample)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightTimeKernel (kernel kernelBody kernelData subst_kernelData kernel_at)
open TwistThetaRightTransposition (timeFactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cell_bound (phase : PTm 2) (i k V j p z y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (hPhase : Γ ⊢[PRAAx] bounded (inst2 phase i y) one one) :
    Γ ⊢[PRAAx] bounded (kernel phase i k V j p z y) V
      (pw (succ k) (num 3)*(succ i*succ i)) := by
  let a := succ i
  let l := succ k
  let m := radiusPoint one V
  let t := radiusPoint a V
  let g := sample (l*a) V j z p
  let U := pw V (num 3)
  let D := pw (l*a) (num 3)
  let E := pw l (num 3)*(a*a)
  have ha : Γ ⊢[PRAAx] le one a := Common.one_le_succ i
  have hl : Γ ⊢[PRAAx] le one l := Common.one_le_succ k
  have hV₂ := positive_product V V hV hV
  have hD := pw_one_le (positive_product l a hl ha) (num 3)
  have hE := positive_product _ _ (pw_one_le hl (num 3)) (positive_product a a ha ha)
  have mesh := bounded_product m t one V a V hV hV (radius_bounded one V hV) (radius_bounded a V hV)
  have weighted : Γ ⊢[PRAAx] bounded (timeFactor phase i V y) a (V*V) :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (bounded_product_one_right hV₂ mesh hPhase)
  have gauss := (sample_bounds (l*a) V j z p (positive_product l a hl ha) hV hj).andE₂
  have cap := bounded_product (timeFactor phase i V y) g a (V*V) U D hV₂ hD weighted gauss
  have cleared : Γ ⊢[PRAAx] (a*U)*E ≐ V*((V*V)*D) := by
    dsimp only [U, E, D]
    ipra_pow_eq
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hV₂ hD) hE
    (le_congr (.eqRefl _) cleared (le_refl _)) cap

def tail (phase : PTm 2) (L M k V j p z y : PTm n) : PTm n :=
  sum (offB (kernelBody phase)) M (pairT L (kernelData k V j p z y))

/-- All later time rows cost at most the reciprocal of the cutoff time
times the inverse cube of the coefficient index. -/
theorem native_tail_bound (phase : PTm 2) (L M k V j p z y : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one)
    (hPhase : Γ ⊢[PRAAx] TwistThetaAmplitudes.unitAmplitudes phase (L+M) y) :
    Γ ⊢[PRAAx] bounded (tail phase L M k V j p z y) V (pw (succ k) (num 3)*L) := by
  have hK : Γ ⊢[PRAAx] le one (pw (succ k) (num 3)) := pw_one_le (Common.one_le_succ k) _
  apply scaled_tail_bound_on _ _ _ _ _ _ hL hK
  unfold scaledRowsBoundedOn
  ipra_enter [hi] with [hV, hj, hPhase]
    using [subst_kernelData, TwistThetaAmplitudes.subst_unitAmplitudes]
  ipra_scope i sh Δ
  let atIndex := sh L+i
  have inRange : Δ ⊢[PRAAx] lt atIndex (sh L+sh M) := by
    exact le_congr (add_succ _ _) (.eqRefl _) (add_le_add₂ (le_refl _) hi)
  have unit := TwistThetaAmplitudes.amplitude_at phase (sh L+sh M) (sh y) atIndex hPhase inRange
  have read := (inst2_offB_pair (Γ := Δ) (kernelBody phase) i (sh L)
    (kernelData (sh k) (sh V) (sh j) (sh p) (sh z) (sh y))).eqTrans
      (kernel_at phase atIndex (sh k) (sh V) (sh j) (sh p) (sh z) (sh y))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
    (cell_bound phase atIndex (sh k) (sh V) (sh j) (sh p) (sh z) (sh y) hV hj unit)

#print axioms cell_bound
#print axioms native_tail_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightColumnTail

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightColumnTail
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPhase
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Remove the finite head and tail of a literal right-edge column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightColumnWindow

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re)
open GaussianCoefficientNameBounds (bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_right)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianReciprocalHorner (qadd_commutative)
open TwistThetaAmplitudes (amplitude_at)
open TwistThetaRightColumnTail (native_tail_bound tail)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightPhase (gridPhase gridData subst_gridData grid_phase_units)
open TwistThetaRightTimeKernel (quadrature kernel_at kernelBody kernelData subst_kernelData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A unit phase and Gaussian give the linear bound from the time weight. -/
theorem head_cell_bound (i k V j p z y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le j one)
    (phase : Γ ⊢[PRAAx] bounded (inst2 gridPhase i y) one one) :
    Γ ⊢[PRAAx] bounded (inst2 (kernelBody gridPhase) i (kernelData k V j p z y))
      (succ i) (V*V) := by
  have hVV := positive_product V V hV hV
  have time := bounded_product _ _ one V (succ i) V hV hV
    (radius_bounded one V hV) (radius_bounded (succ i) V hV)
  have product := bounded_product_one_right hVV time phase
  have arg : Γ ⊢[PRAAx] le one (succ k * succ i) := by ipra_pos
  have gaussian := (sample_bounds _ V j z p arg hV hj).andE₁
  exact bound_congr (kernel_at gridPhase i k V j p z y).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_product_one_right hVV product gaussian)

/-- The literal initial column costs at most the square of its cutoff time. -/
theorem head_bound (L k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] bounded (quadrature gridPhase L k V j p z (gridData r w B V)) (L*L) (V*V) := by
  have hVV := positive_product _ _ hV hV
  have phases := grid_phase_units r w B V L hB hV hw
  ipra_qsum_bound [hi] with [hV, hVV, hj, phases]
    using [quadrature, subst_kernelData, subst_gridData, TwistThetaAmplitudes.subst_unitAmplitudes]
  ipra_scope i sh Δ
  let v := sh V
  let a := succ i
  let x := gridData (sh r) (sh w) (sh B) v
  have phase := amplitude_at gridPhase (sh L) x i phases hi
  have pay : Δ ⊢[PRAAx] le a (sh L) := by
    ipra_le! with [hi] using [a, sh, Syn.shift]
  exact bounded_radius_mono_same hVV pay (head_cell_bound i (sh k) v (sh j) (sh p) (sh z) x hV hj phase)

/-- The compact suffix approximates the entire native column. The two discarded
parts cost the square of the starting time and the inverse-cube tail bound. -/
theorem column_window (L N M k V j p z r w B : PTm n)
    (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    let x := gridData r w B V
    let D := pw (succ k) (num 3)*(L+N)
    Γ ⊢[PRAAx] distanceBounded (quadrature gridPhase ((L+N)+M) k V j p z x)
      (tail gridPhase L N k V j p z x) (V*(V*V)+(L*L)*D) (D*(V*V)) := by
  intro x D
  let rows := kernelBody gridPhase
  let args := kernelData k V j p z x
  let compact := sum (offB rows) N (pairT L args)
  let later := sum (offB rows) M (pairT (L+N) args)
  have splitLater : Γ ⊢[PRAAx] sum rows ((L+N)+M) args ≐ qadd (sum rows (L+N) args) later := by
    ipra_qsum_split (L+N) M using [later]
  have splitHead : Γ ⊢[PRAAx] sum rows (L+N) args ≐ qadd (sum rows L args) compact := by
    ipra_qsum_split L N using [compact]
  have cancelLater := (qsub_congr splitLater (.eqRefl (sum rows (L+N) args))).eqTrans
    (qadd_sub_cancel (sum rows (L+N) args) later (sum_canonical (offB rows) M (pairT (L+N) args)))
  have cancelHead := (qsub_congr
    (splitHead.eqTrans (qadd_commutative (sum rows L args) compact)) (.eqRefl compact)).eqTrans
    (qadd_sub_cancel compact (sum rows L args) (sum_canonical rows L args))
  have hEnd : Γ ⊢[PRAAx] le one (L+N) := by ipra_le! with [hL]
  have hLater := native_tail_bound gridPhase (L+N) M k V j p z x hEnd hV hj
    (grid_phase_units r w B V ((L+N)+M) hB hV hw)
  have tailError : Γ ⊢[PRAAx] distanceBounded (sum rows ((L+N)+M) args) (sum rows (L+N) args) V D :=
    bound_congr cancelLater.eqSymm (.eqRefl _) (.eqRefl _) hLater
  have headError : Γ ⊢[PRAAx] distanceBounded (sum rows (L+N) args) compact (L*L) (V*V) :=
    bound_congr cancelHead.eqSymm (.eqRefl _) (.eqRefl _) (head_bound L k V j p z r w B hB hV hj hw)
  change Γ ⊢[PRAAx] distanceBounded (sum rows ((L+N)+M) args) compact (V*(V*V)+(L*L)*D) (D*(V*V))
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hEnd] using [D]
  ipra_metric_chain [tailError, headError] with [hD, hV]

#print axioms head_bound
#print axioms column_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightColumnWindow

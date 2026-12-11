import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightTimeKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightGaussianBounds
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! Replacing the native normalized weight by the original Mellin power
keeps the literal Gaussian sample at the dilated time. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightNamedKernel

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (re subst_re)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TwistThetaGaussianParityVariation (sample subst_sample)
open TwistThetaRightGaussianBounds (sample_bounds)
open TwistThetaRightPhase (rawPhase subst_rawPhase gridPhase gridData subst_gridData grid_phase_at)
open TwistThetaRightPower (right_weight_comparison)
open TwistThetaRightTimeKernel (kernel kernelData subst_kernelData quadrature kernel_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def namedCell (i k V j p z r w B : PTm n) : PTm n :=
  qmul (qmul (radiusPoint one V) (rawPhase r (shifted w B) B (succ i) V))
    (sample (succ k*succ i) V j z p)

/-- A single column entry can use the original positive-time Mellin
power at real part two. The Gaussian code and mesh weight are shared. -/
theorem named_cell_distance (i k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (namedCell i k V j p z r w B)
      (kernel gridPhase i k V j p z (gridData r w B V))
      (two*V+num 10*succ i) (V*(V*unit r)) := by
  let U := unit r
  let a := succ i
  let m := radiusPoint one V
  let x := radiusPoint a V
  let g := sample (succ k*a) V j z p
  let old := rawPhase r (shifted w B) B a V
  let new := TwistThetaRightPhase.phase r w B a V
  have src : Γ ⊢[PRAAx] GaussianEulerIntegrandName.source w B a V :=
    .andI hB (.andI (Common.one_le_succ i) hV)
  have hVU := positive_product V U hV (unit_positive r)
  have hD := positive_product V (V*U) hV hVU
  have near := right_weight_comparison r w B a V src hw
  have weighted := distance_mul_left hV hVU (radius_bounded one V hV) near
  have hArg := positive_product (Γ := Γ) (succ k) a (Common.one_le_succ k) (Common.one_le_succ i)
  have sameGaussian := GaussianRationalRoundedPower.multiply_distance_bound g _ _ _ _ hD (sample_bounds (succ k*a) V j z p hArg hV hj).andE₁ weighted
  have named : Γ ⊢[PRAAx] qmul g (qmul m old) ≐ namedCell i k V j p z r w B :=
    qmul_commutative g (qmul m old)
  have native : Γ ⊢[PRAAx] qmul g (qmul m (qmul x new)) ≐
      kernel gridPhase i k V j p z (gridData r w B V) := by
    have time := (qmul_associative (Γ := Γ) m x new).eqSymm.eqTrans
      (qmul_congr (.eqRefl (qmul m x)) (grid_phase_at r w B V i).eqSymm)
    exact (qmul_commutative g (qmul m (qmul x new))).eqTrans (qmul_congr time (.eqRefl _))
  exact distance_congr named native (one_mul _) (.eqRefl _) sameGaussian

ipra_subst namedCell [subst_rawPhase, subst_shifted, subst_radiusPoint, subst_sample]

def namedData (k V j p z r w B : PTm n) : PTm n :=
  kernelData k V j p z (pairT (pairT r w) B)

ipra_subst namedData [subst_kernelData]

def namedBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  let d := sndT c
  namedCell (var 0) (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (fstT (fstT d)) (sndT (fstT d)) (sndT d)

def namedQuadrature (H k V j p z r w B : PTm n) : PTm n :=
  sum namedBody H (namedData k V j p z r w B)

theorem named_at (i k V j p z r w B : PTm n) :
    Γ ⊢[PRAAx] inst2 namedBody i (namedData k V j p z r w B) ≐
      namedCell i k V j p z r w B := by
  let data := namedData k V j p z r w B
  let a := fstT data
  let b := fstT (sndT data)
  let c := sndT (sndT data)
  let d := sndT c
  have ha : Γ ⊢[PRAAx] a ≐ pairT k V := by
    unfold a data
    ipra_pair_simp using [namedData, kernelData]
  have hb : Γ ⊢[PRAAx] b ≐ pairT j p := by
    unfold b data
    ipra_pair_simp using [namedData, kernelData]
  have hc : Γ ⊢[PRAAx] c ≐ pairT z (pairT (pairT r w) B) := by
    unfold c data
    ipra_pair_simp using [namedData, kernelData]
  have hd : Γ ⊢[PRAAx] d ≐ pairT (pairT r w) B := (congrSndT hc).eqTrans (snd_pair _ _)
  have he := (congrFstT hd).eqTrans (fst_pair _ _)
  simp only [namedBody, inst2, subst_namedCell, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (namedCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
    with [Prf.eqRefl i, (congrFstT ha).eqTrans (fst_pair _ _),
      (congrSndT ha).eqTrans (snd_pair _ _), (congrFstT hb).eqTrans (fst_pair _ _),
      (congrSndT hb).eqTrans (snd_pair _ _), (congrFstT hc).eqTrans (fst_pair _ _),
      (congrFstT he).eqTrans (fst_pair _ _), (congrSndT he).eqTrans (snd_pair _ _),
      (congrSndT hd).eqTrans (snd_pair _ _)] using [subst_namedCell]

/-- Compare the native time quadrature with the grid using the original
named Mellin power, with no change to the evaluated Gaussian factor. -/
theorem named_quadrature_distance (H k V j p z r w B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hV : Γ ⊢[PRAAx] le one V)
    (hj : Γ ⊢[PRAAx] le j one) (hw : Γ ⊢[PRAAx] ZT.eq (re w) (ZT.ofNat B)) :
    Γ ⊢[PRAAx] distanceBounded (namedQuadrature H k V j p z r w B)
      (quadrature gridPhase H k V j p z (gridData r w B V))
      (H*(two*V+num 10*H)) (V*(V*unit r)) := by
  have hD : Γ ⊢[PRAAx] le one (V*(V*unit r)) := by ipra_pos with [hV, unit_positive (Γ := Γ) r]
  ipra_qsum_dist [hi] with [hB, hV, hj, hw, hD]
    using [namedQuadrature, quadrature, subst_namedData, subst_kernelData, subst_gridData, subst_re, subst_unit]
  ipra_scope i sh Δ
  have near := named_cell_distance i (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B) hB hV hj hw
  have radius : Δ ⊢[PRAAx] le (two*sh V+num 10*succ i) (two*sh V+num 10*sh H) :=
    add_le_add₂ (le_refl _) (mul_le_mul_left (num 10) hi)
  exact distance_congr (named_at i (sh k) (sh V) (sh j) (sh p) (sh z) (sh r) (sh w) (sh B)).eqSymm
    (kernel_at gridPhase i (sh k) (sh V) (sh j) (sh p) (sh z) (gridData (sh r) (sh w) (sh B) (sh V))).eqSymm
    (.eqRefl _) (.eqRefl _) (distance_radius_mono_same hD radius near)

#print axioms named_cell_distance
#print axioms named_quadrature_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRightNamedKernel

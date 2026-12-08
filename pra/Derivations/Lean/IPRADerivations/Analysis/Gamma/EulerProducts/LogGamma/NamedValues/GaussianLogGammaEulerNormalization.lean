import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.RationalCharts.GaussianLogGammaEulerRepresentation
import IPRADerivations.Analysis.Stirling.GammaIncrements.GaussianStirlingGammaFractionalIncrementLogGap
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Normalization of the cofinal Euler logarithm at one

The original denominator at one is the sum of the first N+1 positive
integer logarithms. Cancel the factorial logarithm from the actual
finite head and bound the remaining adjacent logarithm difference.
The cofinal sampler therefore represents exactly zero at one.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianLogGammaEulerNormalization

open_ipra
open ComplexLogarithmRemainder (code oneCode)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianGammaCompactCutoffAlignment (cross_data_congr)
open GaussianGammaCompactCutoffSplit (add_data_congr)
open GaussianLogGammaEulerHead (argument rowData rowBody row_at productF productData sumData)
open GaussianLogGammaEulerResidualRadius (radius)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_at cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (equivalent_of_envelope oneF zeroF zero_at zero_fast)
open GaussianNamedDifference (sample_error)
open GaussianNamedDifferenceQuotientProperness (difference_proper)
open GaussianNamedFiniteProductFamilyCongruence (equalRows)
open GaussianNamedGammaHalfShift (add_cross)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalHorner (ofGaussian qzero)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalSyntheticDivision (qone)
open GaussianRightHalfPlaneLogarithm (source)
open Products (fact)
open RationalArithmetic (select select_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)
local notation "G" => GaussianRightHalfPlaneLogarithm.nameF
local notation "L" => GaussianPositiveRationalLogarithm.data
local notation "I" => GaussianLogGammaFactorialLogSum.logarithmBody
local notation "IF" => GaussianNamedFiniteSumFamily.nameF logF I
local notation "finiteData" => GaussianNamedFiniteSumFamily.data
local notation "F" => GaussianLogGammaEulerHead.nameF
local notation "headData" => GaussianLogGammaEulerHead.data
local notation "denominatorF" => GaussianLogGammaEulerHead.sumF
local notation "diffF" => GaussianNamedDifference.nameF
local notation "diffData" => GaussianNamedDifference.data
local notation "H" => GaussianHarmonicLogarithmName.nameF
local notation "HL" => GaussianHarmonicLogarithmName.data
local notation "C" => GaussianLogGammaEulerCofinal.nameF

def oneData : PTm n := GaussianLogGammaEulerCofinal.canonicalData one zero one zero

@[simp] theorem subst_oneData {m : ℕ} (σ : Fin n → PTm m) :
    Syn.subst σ (oneData : PTm n) = (oneData : PTm m) := by simp [oneData,one]

private theorem unit_source : Γ ⊢[PRAAx] source (one : PTm n) one zero :=
  .andI (.andI (le_refl _) (.orI₁ (.eqRefl _))) (le_refl _)

theorem argument_one : Γ ⊢[PRAAx] argument (one : PTm n) zero one zero ≐ qone := by
  change Γ ⊢[PRAAx] ofGaussian (code (ZT.ofNat one) ⟨select zero zero zero,select zero zero zero⟩) one ≐
    ofGaussian (code (ZT.ofNat one) ⟨zero,zero⟩) one
  ipra_congr! with [select_zero zero zero zero (.eqRefl _)]

private theorem unit_product (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent productF logF (productData one zero one zero N) (L N one) := by
  have hx := GaussianPositiveRationalLogarithm.name_regular N one (.andI hN (le_refl one))
  exact GaussianNameRingLaws.multiply_unit_left constantF logF _ (L N one) (L N one) (constant_regular _) hx
    (cross_data_congr constantF oneF qone _ _ _ argument_one.eqSymm (.eqRefl _)
      (GaussianArctangentExponentialPeriod.constant_one_cross (L N one)))

private theorem unit_rows (N : PTm n) :
    Γ ⊢[PRAAx] equalRows G logF rowBody I (succ N) (rowData one zero one zero) zero := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (succ (Syn.shift N)) :: Γ.map Fm.shift
  let a : PTm (n+1) := one+(var 0)*one
  have rhs : Δ ⊢[PRAAx] L a one ≐ inst2 I (var 0) zero := by
    rw [GaussianLogGammaFactorialLogSum.logarithm_row]
    exact add_data_congr _ _ _ _ (by dsimp only [a]; ipra_ring) (.eqRefl _)
  have moved := cross_data_congr G logF _ _ _ _ (row_at (Γ := Δ) (var 0) one zero one zero).eqSymm rhs
    (GaussianRightHalfPlaneLogarithm.positive_axis a one zero (.andI (.andI (le_add_right _ _) (.orI₁ (.eqRefl _))) (le_refl _)))
  simpa only [Δ,Syn.shift,GaussianLogGammaEulerHead.subst_rowData,ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ,one] using moved

private theorem unit_denominator (N : PTm n) :
    Γ ⊢[PRAAx] crossEquivalent denominatorF logF (sumData one zero one zero N) (L (fact (succ N)) one) :=
  cross_trans denominatorF IF logF _ (finiteData (succ N) zero) _
    (GaussianNamedFiniteSumFamilyCongruence.family_sum_cross G logF rowBody I (succ N) (rowData one zero one zero)
      zero (unit_rows N))
    (cross_symm logF IF _ _ (GaussianLogGammaFactorialLogSum.factorial_logarithm_cross (succ N) zero))

theorem factorial_successor (N : PTm n) : Γ ⊢[PRAAx]
    crossEquivalent logF (addF logF logF) (L (fact (succ N)) one)
      (addData (L (fact N) one) (L (succ N) one)) := by
  have hs := GaussianNamedFiniteSumFamily.regular (Γ := Γ) logF I N zero (GaussianLogGammaFactorialLogSum.logarithm_rows N zero)
  have ha := GaussianPositiveRationalLogarithm.name_regular (fact N) one (.andI (GammaEulerMesh.factorial_positive (Γ := Γ) N) (le_refl one))
  have hb := GaussianPositiveRationalLogarithm.name_regular (Γ := Γ) (succ N) one (.andI (zero_lt_succ N) (le_refl one))
  have append := GaussianNamedFiniteSumFamilySplit.append_cross (Γ := Γ) logF I N zero (GaussianLogGammaFactorialLogSum.logarithm_rows (succ N) zero)
  rw [GaussianLogGammaFactorialLogSum.logarithm_row] at append
  exact cross_trans logF IF (addF logF logF) _ _ _ (GaussianLogGammaFactorialLogSum.factorial_logarithm_cross (succ N) zero)
    (cross_trans IF (addF IF logF) (addF logF logF) _ _ _ append (add_cross IF logF logF logF _ _ _ _ hs ha hb hb
      (cross_symm logF IF _ _ (GaussianLogGammaFactorialLogSum.factorial_logarithm_cross N zero)) (cross_refl _ _ hb)))

theorem original_head_at_one (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent F (diffF logF logF) (headData one zero one zero N)
      (diffData (L N one) (L (succ N) one)) := by
  have ha := GaussianPositiveRationalLogarithm.name_regular (fact N) one (.andI (GammaEulerMesh.factorial_positive (Γ := Γ) N) (le_refl one))
  have hb := GaussianPositiveRationalLogarithm.name_regular N one (.andI hN (le_refl one))
  have hc := GaussianPositiveRationalLogarithm.name_regular (Γ := Γ) (succ N) one (.andI (zero_lt_succ N) (le_refl one))
  have ht := GaussianLogGammaEulerNormalizedHead.product_regular one zero one zero N hN
  have reduce := difference_proper (addF logF productF) (addF logF logF) denominatorF (addF logF logF)
    (addData (L (fact N) one) (productData one zero one zero N)) (addData (L (fact N) one) (L N one))
    (sumData one zero one zero N) (addData (L (fact N) one) (L (succ N) one))
    (add_fast _ _ _ _ ha ht) (add_fast _ _ _ _ ha hb) (GaussianLogGammaEulerHead.sum_regular one zero one zero N unit_source)
    (add_fast _ _ _ _ ha hc) (add_cross logF logF productF logF _ _ _ _ ha ha ht hb (cross_refl _ _ ha) (unit_product N hN))
    (cross_trans (Γ := Γ) denominatorF logF (addF logF logF) _ _ _ (unit_denominator N) (factorial_successor N))
  exact cross_trans F (diffF (addF logF logF) (addF logF logF)) (diffF logF logF) _ _ _
    reduce (GaussianBohrMollerupDifference.cancel_common logF logF logF _ _ _ ha hb hc)

private theorem harmonic_gap (p N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (qsub (ap2 H p (HL N one)) (ap2 H p (HL (succ N) one))) qzero one N := by
  have gap : Γ ⊢[PRAAx] distanceBounded (ap2 H p (pairT (succ N) one))
      (ap2 H p (pairT (pred (succ N)) one)) one (pred (succ N)) :=
    GaussianStirlingGammaFractionalIncrementLogGap.log_gap (succ N) p
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_right one hN))
  have exactGap : Γ ⊢[PRAAx] distanceBounded (ap2 H p (pairT N one)) (ap2 H p (pairT (succ N) one)) one N := by
    ipra_metric_chain [gap] with [pred_succ (Γ := Γ) N]
  exact (GaussianReconstructionRoots.distance_zero_iff _ _ _ hN).iffMpr exactGap

theorem original_head_error_at_one (p N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (ap2 F p (headData one zero one zero N)) qzero
      (unit p+num 8*N) (N*unit p) := by
  have hOld : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source N one := .andI hN (le_refl one)
  have hNew : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source (succ N) one := .andI (zero_lt_succ N) (le_refl one)
  have hb := GaussianHarmonicLogarithmName.name_regular N one hOld
  have hd := GaussianHarmonicLogarithmName.name_regular (succ N) one hNew
  have translate := difference_proper logF H logF H (L N one) (HL N one) (L (succ N) one) (HL (succ N) one)
    (GaussianPositiveRationalLogarithm.name_regular N one hOld) hb
    (GaussianPositiveRationalLogarithm.name_regular (succ N) one hNew) hd
    (GaussianHarmonicLogarithmName.cross_original N one hOld) (GaussianHarmonicLogarithmName.cross_original (succ N) one hNew)
  have cross := cross_at F (diffF H H) (headData one zero one zero N) (diffData (HL N one) (HL (succ N) one)) p p
    (cross_trans F (diffF logF logF) (diffF H H) _ _ _ (original_head_at_one N hN) translate)
  ipra_metric_chain [cross, sample_error H H (HL N one) (HL (succ N) one) p hb hd, harmonic_gap p N hN]
    with [unit_positive (Γ := Γ) p, hN]

private theorem cofinal_at_one_diagonal (p : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ap2 C p oneData) (ap2 zeroF p zero) (num 13) (unit p) := by
  let R : PTm n := radius one zero
  let T := GaussianLogGammaEulerCofinal.cutoff R p
  let U := unit p
  let N := T+U
  have hT : Γ ⊢[PRAAx] le T N := le_add_right _ _
  have hp : Γ ⊢[PRAAx] le one U := unit_positive p
  have hN : Γ ⊢[PRAAx] le one N := le_trans (GaussianLogGammaEulerCofinal.cutoff_positive R p) hT
  have hU : Γ ⊢[PRAAx] le U N := le_add_left _ _
  have cost : Γ ⊢[PRAAx] GaussianLogGammaEulerCofinal.cost R ≐ two := by dsimp only [R,GaussianLogGammaEulerCofinal.cost,radius]; ipra_ring
  have left := GaussianLogGammaEulerCofinal.canonical_original_cutoff_distance p p one zero one zero N
    unit_source hN (le_trans (GaussianLogGammaEulerCofinal.cutoff_large R p) hT)
  have leftSmall : Γ ⊢[PRAAx] distanceBounded (ap2 C p oneData) (ap2 F p (headData one zero one zero N)) (num 4) U := by
    ipra_radius_mono left with [hp]
    have ec := natEq cost
    dsimp only [R, U] at *
    ipra_le 2*𝔞(unit p)*𝔞(unit p)*sl hU using linear_combination -(𝔞(unit p))^3*ec
  ipra_metric_chain [leftSmall, original_head_error_at_one p N hN] with [hp, hN, zero_at p zero]

theorem cofinal_at_one : Γ ⊢[PRAAx] crossEquivalent C zeroF (oneData : PTm n) zero := by
  refine equivalent_of_envelope C zeroF oneData zero (num 13)
    (GaussianLogGammaEulerCofinal.canonical_regular one zero one zero unit_source) (zero_fast zero) (.allI ?_)
  simpa only [Syn.shift,subst_oneData,ConciseIPRA.PTm.subst_zero,PTm.subst_num] using
    cofinal_at_one_diagonal (Γ := Γ.map Fm.shift) (var 0)

theorem at_represented_one (A B D neg : PTm n) (h : Γ ⊢[PRAAx] source A D neg)
    (e : Γ ⊢[PRAAx] argument A B D neg ≐ qone) : Γ ⊢[PRAAx]
    crossEquivalent C zeroF (GaussianLogGammaEulerCofinal.canonicalData A B D neg) zero :=
  cross_trans C C zeroF _ oneData _
    (GaussianLogGammaEulerRepresentation.canonical_cross A B D neg one zero one zero h unit_source
      (e.eqTrans argument_one.eqSymm)) cofinal_at_one

theorem actual_Euler_log_Gamma_at_one_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] crossEquivalent C zeroF oneData zero :=
  cofinal_at_one

theorem actual_Euler_log_Gamma_at_represented_one_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (source (var 0) (var 2) (var 3) ⟶ (argument (var 0) (var 1) (var 2) (var 3) ≐ qone) ⟶
        crossEquivalent C zeroF (GaussianLogGammaEulerCofinal.canonicalData (var 0) (var 1) (var 2) (var 3)) zero) :=
  closeUniv 4 (.impI (.impI (at_represented_one _ _ _ _ Prf.hyp1 Prf.hyp0)))

theorem actual_original_Euler_log_Gamma_at_one_finite_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (le one (var 0) ⟶ crossEquivalent F (diffF logF logF) (headData one zero one zero (var 0))
        (diffData (L (var 0) one) (L (succ (var 0)) one))) :=
  closeUniv 1 (.impI (original_head_at_one _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianLogGammaEulerNormalization

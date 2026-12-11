import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierPeriodizationContinuity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerWeightedSpectrum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedFourierFold

/-! Each weighted Fejér mode pair gives the original periodized
Fourier coefficient at its reduced frequency difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerPeriodizedSpectrum

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveGram (frequency subst_frequency gram_row)
open CharacterRootConjugateComplement (innerProductBudget conjugateBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPeriodization (period periodBody period_at)
open GaussianFourierPeriodizationContinuity (period_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open TwistThetaFejerMean (energy_pair_at)
open TwistThetaFejerWeightedSpectrum (matrix matrix_at)
open TwistThetaPeriodizedFourierFold (coefficient coefficientBody coefficient_row_at mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairFrequency (P M t : PTm n) : PTm n := frequency P (quo t M) (rem t M)
ipra_subst pairFrequency

def columnData (p q c d P M K : PTm n) : PTm n :=
  TwistThetaFejerWeightedSpectrum.data p P M (GaussianFourierPeriodization.data q c d P K)
ipra_subst columnData

private theorem column_sample (p q s c d P M K t r : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (small : Γ ⊢[PRAAx] le M P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (inst3 (matrix periodBody) r t (columnData p q c d P M K))
      (inst2 coefficientBody r (TwistThetaPeriodizedFourierFold.data p q c d P (pairFrequency P M t) K))
      ((num 4*K)*innerProductBudget) (unit s) := by
  let y := GaussianFourierPeriodization.data q c d P K
  let a := quo t M
  let b := rem t M
  let z := period q c d P K r
  let j := pairFrequency P M t
  have hB : Γ ⊢[PRAAx] lt b P := le_trans (div_mod_at (x := t) (Common.pos_of_one_le hM)).andE₂ small
  have gram := gram_row p P a b r s hP hB hp
  have reindexed := CharacterAdditiveCycleCancellation.row_at (Γ := Γ) p P j r
  have point := distance_congr (energy_pair_at p P M r t).eqSymm reindexed (.eqRefl _) (.eqRefl _) gram
  have raw := distance_mul_left_one (unit_positive s) (period_bound q c d P K r hP hd) point
  have lhs := (matrix_at (Γ := Γ) periodBody p P M y r t).eqTrans (qmul_congr (period_at q c d P K r) (.eqRefl _))
  have rhs := (coefficient_row_at (Γ := Γ) p q c d P j K r).eqTrans (qmul_commutative (mode p P j r) z)
  exact distance_congr lhs.eqSymm rhs.eqSymm (.eqRefl _) (.eqRefl _) raw

/-- Integrating one pair column on the period grid yields the original
Fourier coefficient with the row's error budget unchanged by averaging. -/
theorem weighted_column_matches (p q s c d P M K t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (small : Γ ⊢[PRAAx] le M P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (weight one one P) (column (matrix periodBody) t P (columnData p q c d P M K)))
      (coefficient p q c d P (pairFrequency P M t) K) ((num 4*K)*innerProductBudget) (unit s) := by
  let A := (num 4*K)*innerProductBudget
  let x := columnData p q c d P M K
  let y := TwistThetaPeriodizedFourierFold.data p q c d P (pairFrequency P M t) K
  have hU := unit_positive (Γ := Γ) s
  have hp' := hp
  have sum : Γ ⊢[PRAAx] distanceBounded (column (matrix periodBody) t P x)
      (GaussianRationalFiniteSum.sum coefficientBody P y) (P*A) (unit s) := by
    unfold column
    apply qsum_distance_bounded (columnBody (matrix periodBody)) coefficientBody P (pairT t x) y A (unit s) hU
    ipra_enter [_live] with [hP, hM, hd, small, hp'] using [x, y, A, Syn.shift, subst_pairT, subst_columnData,
      TwistThetaPeriodizedFourierFold.subst_data, subst_pairFrequency,
      phasePrecisionFloor, unit, innerProductBudget, conjugateBudget, CharacterCyclicRootMultiplication.cyclicProductBudget,
      CharacterRootWrappedProduct.wrapBudget, CharacterRootComplement.complementProductBudget,
      CharacterRootPhaseCutoffs.productBudget, PTm.subst_mul, subst_ap2]
    let sh (u : PTm n) := Syn.shift u
    let r : PTm (n+1) := var 0
    let z := columnData (sh p) (sh q) (sh c) (sh d) (sh P) (sh M) (sh K)
    have left := congrInst3 (Γ := lt r (sh P) :: Γ.map Fm.shift) (matrix periodBody) (.eqRefl r)
      (fst_pair (sh t) z) (snd_pair (sh t) z)
    exact distance_congr left.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (column_sample (sh p) (sh q) (sh s) (sh c) (sh d) (sh P) (sh M) (sh K) (sh t) r hP hM hd small hp')
  have W := positive_product (Γ := Γ) one P (le_refl one) hP
  have raw := distance_mul_left W hU (weight_bound one one P (le_refl one) hP) sum
  refine distance_radius_mono _ _ _ _ _ _ (positive_product _ _ W hU) hU ?_ raw
  unfold A
  ipra_le 0

#print axioms weighted_column_matches

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerPeriodizedSpectrum

import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerPeriodizedSpectrum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedModeReflection

/-! After exact reflection of negative frequencies, the finite Fejér
convolution compares to one sum of absolute mode-difference models. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerPairAssembly

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootConjugateComplement (innerProductBudget conjugateBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPeriodization (periodBody)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFubini (columnSumBody columnFirst column_sum_at)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight subst_weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianReconstructionRoots (distance_triangle)
open QSumTactics (qsum_distance_bounded)
open TwistThetaFejerApproximation (convolution)
open TwistThetaFejerPeriodizedSpectrum (pairFrequency columnData subst_columnData weighted_column_matches)
open TwistThetaFejerWeightedSpectrum (matrix convolution_by_pairs)
open TwistThetaPeriodizedFourierFold (coefficient coefficientBody subst_data)
open TwistThetaPeriodizedModeReflection (positive_pair_coefficient negative_pair_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def magnitude (M t : PTm n) : PTm n :=
  monus (quo t M) (rem t M)+monus (rem t M) (quo t M)
ipra_subst magnitude

def modelData (M z : PTm n) : PTm n := pairT M z
ipra_subst modelData

def modelBody (f : PTm 2) : PTm 2 :=
  inst2 f (magnitude (fstT (var 1)) (var 0)) (sndT (var 1))

theorem model_at (f : PTm 2) (M z t : PTm n) :
    Γ ⊢[PRAAx] inst2 (modelBody f) t (modelData M z) ≐ inst2 f (magnitude M t) z := by
  have e : Γ ⊢[PRAAx] magnitude (fstT (modelData M z)) t ≐ magnitude M t := by
    ipra_congr (magnitude (var 0) (var 1) : PTm 2) with [fst_pair M z, .eqRefl t] using [modelData, subst_magnitude]
  change Γ ⊢[PRAAx] Syn.subst ![t, modelData M z] (modelBody f) ≐ _
  simpa only [modelData, modelBody, subst_inst2, subst_magnitude, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    congrInst2 f e (snd_pair M z)

private theorem pair_matches_magnitude (p q c d P M K t : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M)
    (small : Γ ⊢[PRAAx] le M P) (ht : Γ ⊢[PRAAx] lt t (M*M)) :
    Γ ⊢[PRAAx] (coefficient p q c d P (pairFrequency P M t) K ≐ coefficient p q c d P (magnitude M t) K) ⋏
      le (magnitude M t) M := by
  let a := quo t M
  let b := rem t M
  have ha : Γ ⊢[PRAAx] lt a M := Division.quo_lt_of_lt_mul (Common.pos_of_one_le hM) ht
  have hb : Γ ⊢[PRAAx] lt b M := (div_mod_at (x := t) (Common.pos_of_one_le hM)).andE₂
  have room : Γ ⊢[PRAAx] le b P := le_trans (le_of_lt hb) small
  have order := le_total (Γ := Γ) b a
  ipra_rcases order as up | down with [hP, ha, hb, room]
  · have e := (congrAdd (.eqRefl (monus a b)) up).eqTrans (add_zero _)
    apply Prf.andI
    · have fromPositive := positive_pair_coefficient p q c d P a b K hP room up
      exact fromPositive.eqTrans (by
        ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
          with [.eqRefl p, .eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, e.eqSymm, .eqRefl K]
          using [coefficient, subst_data, magnitude, a, b])
    · exact le_congr e.eqSymm (.eqRefl _) (le_trans (GaussianMonicResidualRadius.monus_le_left a b) (le_of_lt ha))
  · have e := (congrAdd down (.eqRefl (monus b a))).eqTrans (zero_add _)
    apply Prf.andI
    · have fromNegative := negative_pair_coefficient p q c d P a b K hP room down
      exact fromNegative.eqTrans (by
        ipra_congr (coefficient (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
          with [.eqRefl p, .eqRefl q, .eqRefl c, .eqRefl d, .eqRefl P, e.eqSymm, .eqRefl K]
          using [coefficient, subst_data, magnitude, a, b])
    · exact le_congr e.eqSymm (.eqRefl _) (le_trans (GaussianMonicResidualRadius.monus_le_left b a) (le_of_lt hb))

def coefficientModels (f : PTm 2) (p q c d P M K z A D : PTm n) : Fm PTm n := .all
  (le (var 0) (Syn.shift M) ⟶ distanceBounded
    (coefficient (Syn.shift p) (Syn.shift q) (Syn.shift c) (Syn.shift d) (Syn.shift P) (var 0) (Syn.shift K))
    (inst2 f (var 0) (Syn.shift z)) (Syn.shift A) (Syn.shift D))

ipra_subst coefficientModels [coefficient, subst_data, Syn.subst_shift, Syn.shift_subst]

theorem coefficient_model_at (f : PTm 2) (p q c d P M K z A D j : PTm n)
    (h : Γ ⊢[PRAAx] coefficientModels f p q c d P M K z A D) (hj : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] distanceBounded (coefficient p q c d P j K) (inst2 f j z) A D := by
  have instanceAt : Γ ⊢[PRAAx] le j M ⟶ distanceBounded (coefficient p q c d P j K) (inst2 f j z) A D := by
    ipra_elim h at j using [coefficientModels, coefficient, subst_data]
  exact .impE instanceAt hj

/-- Weighting all mode pairs multiplies the per-mode approximation
radius by the mode cutoff, exactly as in the Fejér kernel. -/
theorem convolution_models (f : PTm 2) (p q s c d P M K z A D : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (small : Γ ⊢[PRAAx] le M P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (hD : Γ ⊢[PRAAx] le one D) (models : Γ ⊢[PRAAx] coefficientModels f p q c d P M K z A D) :
    let L := (num 4*K)*innerProductBudget
    let U := unit s
    Γ ⊢[PRAAx] distanceBounded
      (convolution periodBody p P M (GaussianFourierPeriodization.data q c d P K))
      (qmul (weight one one M) (sum (modelBody f) (M*M) (modelData M z)))
      (M*(L*D+A*U)) (U*D) := by
  intro L U
  let Q := L*D+A*U
  let V := U*D
  let G := matrix periodBody
  let y := columnData p q c d P M K
  let v := pairT P y
  let w := weight one one P
  let W := weight one one M
  let g := columnSumBody G
  have hV := positive_product (Γ := Γ) U D (unit_positive s) hD
  have hW := positive_product (Γ := Γ) one M (le_refl _) hM
  have aggregate : Γ ⊢[PRAAx] distanceBounded (sum (multiplyBody g) (M*M) (pairT w v))
      (sum (modelBody f) (M*M) (modelData M z)) ((M*M)*Q) V := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hV
    ipra_enter [ht] with [hP, hM, hd, small, hp, hD, models] using [v, w, y, Q, V, L, U, Syn.shift,
      subst_weight, subst_pairT, subst_columnData, subst_modelData, subst_coefficientModels, phasePrecisionFloor,
      unit, innerProductBudget, conjugateBudget, CharacterCyclicRootMultiplication.cyclicProductBudget,
      CharacterRootWrappedProduct.wrapBudget, CharacterRootComplement.complementProductBudget,
      CharacterRootPhaseCutoffs.productBudget, PTm.subst_mul, PTm.subst_add]
    let sh (u : PTm n) := Syn.shift u
    let t : PTm (n+1) := var 0
    let F := magnitude (sh M) t
    have pair := pair_matches_magnitude (sh p) (sh q) (sh c) (sh d) (sh P) (sh M) (sh K) t hP hM small ht
    have next := coefficient_model_at f (sh p) (sh q) (sh c) (sh d) (sh P) (sh M) (sh K) (sh z) (sh A) (sh D) F models pair.andE₂
    have first := weighted_column_matches (sh p) (sh q) (sh s) (sh c) (sh d) (sh P) (sh M) (sh K) t hP hM hd small hp
    have row := distance_triangle _ _ _ _ _ _ _ (unit_positive (sh s)) hD
      (distance_congr (.eqRefl _) pair.andE₁ (.eqRefl _) (.eqRefl _) first) next
    let y' := columnData (sh p) (sh q) (sh c) (sh d) (sh P) (sh M) (sh K)
    let wt := weight one one (sh P)
    let Δ := lt t (sh M*sh M) :: Γ.map Fm.shift
    have eq := (multiply_body_at (Γ := Δ) g wt t (pairT (sh P) y')).eqTrans
      (qmul_congr (.eqRefl _) (column_sum_at G t (sh P) y'))
    exact distance_congr eq.eqSymm (model_at f (sh M) (sh z) t).eqSymm (.eqRefl _) (.eqRefl _) row
  have scaled := distance_mul_left hW hV (weight_bound one one M (le_refl _) hM) aggregate
  have rearrange : Γ ⊢[PRAAx] qmul w (qmul W (columnFirst G P (M*M) y)) ≐
      qmul W (sum (multiplyBody g) (M*M) (pairT w v)) :=
    ((qmul_associative w W _).eqSymm.eqTrans (qmul_congr (qmul_commutative w W) (.eqRefl _))).eqTrans
      ((qmul_associative W w _).eqTrans (qmul_congr (.eqRefl _) (sum_multiply g w (M*M) v).eqSymm))
  have read := (convolution_by_pairs (Γ := Γ) periodBody p P M (GaussianFourierPeriodization.data q c d P K) hM).eqTrans rearrange
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hV) hV
    (le_of_eq_add (d := zero) (by unfold Q; ipra_ring)) (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) scaled)

#print axioms convolution_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerPairAssembly

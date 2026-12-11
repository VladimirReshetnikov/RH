import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalCyclicShift
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterCyclicRootMultiplication
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaPeriodizedFourierFold
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! The finite Fourier transform of a translated cyclic row has the
original complementary root multiplier, with the finite phase error. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCyclicFourierShift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr rem_mul_congr2 rem_add_mul)
open CharacterCyclicRootMultiplication (cyclic_root_product cyclicProductBudget)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit subst_unit unit_positive)
open GaussianRationalCyclicShift (shiftedBody shifted_at sum_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalFiniteSum (sum sum_congr_bounded multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (weight subst_weight weight_bound)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open QSumTactics (qsum_distance_bounded)
open TwistThetaPeriodizedFourierFold (mode subst_mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def data (p P j x : PTm n) : PTm n := pairT (pairT p (pairT P j)) x
ipra_subst data

def body (f : PTm 2) : PTm 2 :=
  let z := fstT (var 1)
  qmul (mode (fstT z) (fstT (sndT z)) (sndT (sndT z)) (var 0))
    (inst2 f (var 0) (sndT (var 1)))

theorem row_at (f : PTm 2) (p P j x r : PTm n) : Γ ⊢[PRAAx]
    inst2 (body f) r (data p P j x) ≐ qmul (mode p P j r) (inst2 f r x) := by
  let y := data p P j x
  change Γ ⊢[PRAAx] Syn.subst ![r,y] (body f) ≐ _
  simp only [body, subst_qmul, subst_mode, subst_inst2, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine qmul_congr ?_ (congrInst2 f (.eqRefl r) (snd_pair _ _))
  have ep : Γ ⊢[PRAAx] fstT (fstT y) ≐ p := by ipra_pair_simp using [y, data]
  have eP : Γ ⊢[PRAAx] fstT (sndT (fstT y)) ≐ P := by ipra_pair_simp using [y, data]
  have ej : Γ ⊢[PRAAx] sndT (sndT (fstT y)) ≐ j := by ipra_pair_simp using [y, data]
  ipra_congr (mode (var 0) (var 1) (var 2) (var 3) : PTm 4) with [ep, eP, ej, .eqRefl r] using [subst_mode]

def coefficient (f : PTm 2) (p P j x : PTm n) : PTm n :=
  qmul (weight one one P) (sum (body f) P (data p P j x))
ipra_subst coefficient

def shiftPhase (p P j a : PTm n) : PTm n := mode p P j (monus P a)
ipra_subst shiftPhase [PTm.subst_monus]

private theorem phase_row (p P j a r s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (mode p P j r)
      (qmul (shiftPhase p P j a) (mode p P j (rem (a+r) P))) cyclicProductBudget (unit s) := by
  let b := monus P a
  let t := rem (a+r) P
  have pos := Common.pos_of_one_le hP
  have eu : Γ ⊢[PRAAx] rem (j*b) P ≐ rem (rem (j*b) P) P :=
    (Division.rem_idempotent (x := j*b) pos).eqSymm
  have ev : Γ ⊢[PRAAx] rem (j*t) P ≐ rem (j*(a+r)) P :=
    rem_mul_congr2 pos (.eqRefl (rem j P)) (Division.rem_idempotent (x := a+r) pos)
  have e : Γ ⊢[PRAAx] rem (rem (j*b) P+rem (j*t) P) P ≐ rem (j*r) P := by
    have split := eq_add_of_le ha
    have index : Γ ⊢[PRAAx] j*b+j*(a+r) ≐ P*j+j*r := by
      unfold b
      ipra_lc -𝔞 j*natEq split
    exact (rem_add_congr pos (eu.eqSymm) ((Division.rem_idempotent (x := j*t) pos).eqTrans ev)).eqTrans
      ((congrAp2 remF index (.eqRefl P)).eqTrans (rem_add_mul pos j (j*r)))
  have read : Γ ⊢[PRAAx] rootSample p P (rem (rem (j*b) P+rem (j*t) P) P) ≐ mode p P j r := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl P, e] using [subst_rootSample, mode]
  have raw := cyclic_root_product p P (rem (j*b) P) (rem (j*t) P) s hP
    (div_mod_at pos).andE₂ (div_mod_at pos).andE₂ hp
  exact distance_symmetric _ _ _ _ (unit_positive s) (distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) raw)

private theorem translated_row (f : PTm 2) (p P j a x r s B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (amplitudes : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    let X := GaussianRationalCyclicShift.data P a x
    let y := data p P j x
    let v := shiftPhase p P j a
    let Y := GaussianRationalCyclicShift.data P a y
    Γ ⊢[PRAAx] distanceBounded (inst2 (body (shiftedBody f)) r (data p P j X))
      (inst2 (multiplyBody (shiftedBody (body f))) r (pairT v Y)) (B*cyclicProductBudget) (unit s) := by
  intro X y v Y
  let t := rem (a+r) P
  let z := inst2 f t x
  let R := mode p P j r
  let T := mode p P j t
  have live : Γ ⊢[PRAAx] lt t P := (div_mod_at (Common.pos_of_one_le hP)).andE₂
  have norm := summand_bound_at f P x B one t amplitudes live
  have left := (row_at (Γ := Γ) (shiftedBody f) p P j X r).eqTrans
    (qmul_congr (.eqRefl R) (shifted_at f P a x r))
  have row := (shifted_at (Γ := Γ) (body f) P a y r).eqTrans (row_at f p P j x t)
  have right := (multiply_body_at (Γ := Γ) (shiftedBody (body f)) v r Y).eqTrans
    ((qmul_congr (.eqRefl v) row).eqTrans (qmul_associative v T z).eqSymm)
  exact distance_congr (left.eqTrans (qmul_commutative R z)).eqSymm
    (right.eqTrans (qmul_commutative (qmul v T) z)).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one (unit_positive s) norm (phase_row p P j a r s hP ha hp))

/-- A cyclic translation by `a` multiplies the `j`th finite Fourier
coefficient by the actual root at the complementary phase. -/
theorem coefficient_shift (f : PTm 2) (p P j a x s B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le a P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (amplitudes : Γ ⊢[PRAAx] summandsBounded f P x B one) :
    Γ ⊢[PRAAx] distanceBounded (coefficient (shiftedBody f) p P j (GaussianRationalCyclicShift.data P a x))
      (qmul (shiftPhase p P j a) (coefficient f p P j x)) (B*cyclicProductBudget) (unit s) := by
  let X := GaussianRationalCyclicShift.data P a x
  let y := data p P j x
  let Y := GaussianRationalCyclicShift.data P a y
  let v := shiftPhase p P j a
  let F := shiftedBody (body f)
  let w := weight one one P
  let L := B*cyclicProductBudget
  have hU := unit_positive (Γ := Γ) s
  have hW := positive_product (Γ := Γ) one P (le_refl one) hP
  have rows : Γ ⊢[PRAAx] distanceBounded (sum (body (shiftedBody f)) P (data p P j X))
      (sum (multiplyBody F) P (pairT v Y)) (P*L) (unit s) := by
    apply qsum_distance_bounded _ _ _ _ _ _ _ hU
    ipra_enter [_live] with [hP, ha, hp, amplitudes] using [X, Y, y, v, L, Syn.shift, subst_data,
      GaussianRationalCyclicShift.subst_data, subst_shiftPhase, subst_pairT, subst_unit,
      phasePrecisionFloor, subst_summandsBounded, PTm.subst_mul, cyclicProductBudget,
      CharacterRootWrappedProduct.wrapBudget, CharacterRootPhaseCutoffs.productBudget]
    ipra_scope r sh Δ
    exact translated_row f (sh p) (sh P) (sh j) (sh a) (sh x) r (sh s) (sh B) hP ha hp amplitudes
  have mul := distance_mul_left hW hU (weight_bound one one P (le_refl one) hP) rows
  have reindex := (sum_multiply (Γ := Γ) F v P Y).eqTrans
    (qmul_congr (.eqRefl v) (sum_shifted (body f) P a y hP ha))
  have read := (qmul_congr (.eqRefl w) reindex).eqTrans
    ((qmul_associative w v (sum (body f) P y)).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative w v) (.eqRefl _)).eqTrans (qmul_associative v w _)))
  apply distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hW hU) hU
    (le_of_eq_add (d := zero) (by unfold L; ipra_ring)) mul

#print axioms coefficient_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCyclicFourierShift

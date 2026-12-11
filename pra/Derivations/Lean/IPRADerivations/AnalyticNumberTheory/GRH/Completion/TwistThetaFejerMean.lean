import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussParseval

/-! The literal sampled Fourier kernel has the correct mean on a
finite period grid. The proof reuses the existing additive Gram matrix
and the exact finite energy rearrangement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerMean

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditiveGram (gram row_at)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalConjugationFiniteOperations (pointBody point_body_at)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFlatMatrixSum (flatBody flatSum flat_body_at flat_eq_row_first)
open GaussianRationalFrequencyEnergy (energy energyMatrix energy_by_pairs matrix_at)
open GaussianRationalFubini (column columnFirst row rowFirst)
open GaussianRationalHorner (ofGaussian_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (naturalPoint natScale subst_naturalPoint)
open GaussianRationalOuterProductSum (entry entry_at)
open GaussianRationalRiemannRefinement (constantBody constant_sum)
open GaussianRationalSingleSlotSum (slot slotSum slot_at subst_slot sum_slot)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_bounded)
open TwistThetaGaussParseval (gram_target gramBudget subst_gramBudget subst_separation_precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At grid position `k`, sum the first `M` original sampled root modes. -/
def modeBody : PTm 2 :=
  let y := var 1
  let k := fstT (fstT y)
  let p := fstT (sndT y)
  let P := sndT (sndT y)
  rootSample p P (rem (var 0*k) P)

def modeSum (p P M k : PTm n) : PTm n := sum modeBody M (pairT (pairT k M) (pairT p P))

theorem mode_at (p P M k a : PTm n) :
    Γ ⊢[PRAAx] inst2 modeBody a (pairT (pairT k M) (pairT p P)) ≐ rootSample p P (rem (a*k) P) := by
  simp only [modeBody, inst2, subst_rootSample, subst_ap2, subst_fstT, subst_sndT, PTm.subst_mul, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let y := pairT (pairT k M) (pairT p P)
  have readP : Γ ⊢[PRAAx] sndT (sndT y) ≐ P := by ipra_pair_simp using [y]
  have readp : Γ ⊢[PRAAx] fstT (sndT y) ≐ p := by ipra_pair_simp using [y]
  have readK : Γ ⊢[PRAAx] fstT (fstT y) ≐ k := by ipra_pair_simp using [y]
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
    with [readp, readP, congrAp2 remF (congrMul (.eqRefl a) readK) readP] using [subst_rootSample, y]

/-- Read the original pair of mode samples in one row of the energy matrix. -/
theorem energy_pair_at (p P M k t : PTm n) : Γ ⊢[PRAAx]
    inst3 (energyMatrix modeBody) k t (pairT M (pairT p P)) ≐
      inst2 CharacterAdditiveGram.body k (CharacterAdditiveGram.data p P (quo t M) (rem t M)) := by
  let a := quo t M
  let b := rem t M
  let z := pairT (pairT k M) (pairT p P)
  refine (matrix_at modeBody M k t (pairT p P)).eqTrans ?_
  rw [entry_at, point_body_at]
  exact (qmul_congr ((congrInst2 _ (.eqRefl a) (fst_pair z z)).eqTrans (mode_at p P M k a))
    (point_congr ((congrInst2 _ (.eqRefl b) (snd_pair z z)).eqTrans (mode_at p P M k b)))).eqTrans
    (CharacterAdditiveGram.row_at p P a b k).eqSymm

private theorem gram_column (p P M t : PTm n) :
    Γ ⊢[PRAAx] column (energyMatrix modeBody) t P (pairT M (pairT p P)) ≐ gram p P (quo t M) (rem t M) := by
  unfold column gram
  ipra_qsum_congr [_live] using [Syn.shift, subst_ap2, subst_pairT, CharacterAdditiveGram.subst_data]
  let sh (u : PTm n) := Syn.shift u
  exact energy_pair_at (sh p) (sh P) (sh M) (var 0) (sh t)

private def diagonal : PTm 3 := slot (var 1) (var 0) (naturalPoint (var 2))

private theorem diagonal_at (i j P : PTm n) :
    inst3 diagonal i j P = slot j i (naturalPoint P) := by
  change Syn.subst ![i,j,P] (slot (var 1) (var 0) (naturalPoint (var 2))) = _
  simp only [subst_slot, subst_naturalPoint, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem natural_canonical (P : PTm n) : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (naturalPoint P) :=
  ofGaussian_canonical _ _ (le_refl one)

private theorem diagonal_row (i M P : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] row diagonal i M P ≐ naturalPoint P := by
  refine (?_ : Γ ⊢[PRAAx] row diagonal i M P ≐ slotSum i M (naturalPoint P)).eqTrans
    (sum_slot i M (naturalPoint P) (natural_canonical P) hi)
  ipra_qsum_congr [_live] using [row, slotSum, subst_naturalPoint, Syn.shift]
  rw [diagonal_at]
  exact (slot_at (Syn.shift i) (var 0) (naturalPoint (Syn.shift P))).eqSymm

private theorem diagonal_fold (M P : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] flatSum diagonal M M P ≐ natScale M (naturalPoint P) := by
  refine (flat_eq_row_first diagonal M M P hM).eqTrans
    ((?_ : Γ ⊢[PRAAx] rowFirst diagonal M M P ≐ sum constantBody M (naturalPoint P)).eqTrans (constant_sum _ _))
  ipra_qsum_congr [hi] using [rowFirst, constantBody, inst2, subst_naturalPoint, Syn.shift, Syn.subst_var, Matrix.cons_val_one]
  exact diagonal_row (var 0) (Syn.shift M) (Syn.shift P) hi

private theorem normalized_column (p P M t s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hi : Γ ⊢[PRAAx] lt t (M*M)) (hs : Γ ⊢[PRAAx] le (separationPrecision P) s)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded
      (column (energyMatrix modeBody) t P (pairT M (pairT p P)))
      (inst2 (flatBody diagonal) t (pairT M P)) (gramBudget P) (unit s) := by
  let a := quo t M
  let b := rem t M
  have pos := Common.pos_of_one_le hM
  have ha : Γ ⊢[PRAAx] lt a P := le_trans (Division.quo_lt_of_lt_mul pos hi) small
  have hb : Γ ⊢[PRAAx] lt b P := le_trans (div_mod_at (x := t) pos).andE₂ small
  have left := gram_column (Γ := Γ) p P M t
  have right : Γ ⊢[PRAAx] inst2 (flatBody diagonal) t (pairT M P) ≐ slot b a (naturalPoint P) := by
    refine (flat_body_at diagonal M t P).eqTrans ?_
    rw [diagonal_at]
    exact .eqRefl _
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) (gram_target p P a b s hP ha hb hs hp)

set_option maxHeartbeats 250000 in
/-- The squared power sum over the original `M` sampled root modes,
accumulated on the full period grid, differs from its exact diagonal
mass by the summed dyadic Gram error. -/
theorem fejer_mean_energy (p P M s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (small : Γ ⊢[PRAAx] le M P)
    (hs : Γ ⊢[PRAAx] le (separationPrecision P) s) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (energy modeBody P M (pairT p P)) (natScale M (naturalPoint P))
      ((M*M)*gramBudget P) (unit s) := by
  have close : Γ ⊢[PRAAx] distanceBounded (columnFirst (energyMatrix modeBody) P (M*M) (pairT M (pairT p P)))
      (flatSum diagonal M M P) ((M*M)*gramBudget P) (unit s) := by
    apply qsum_distance_bounded (GaussianRationalFubini.columnSumBody (energyMatrix modeBody)) (flatBody diagonal)
      (M*M) (pairT P (pairT M (pairT p P))) (pairT M P) (gramBudget P) (unit s) (unit_positive s)
    ipra_enter [hi] with [hP, hM, small, hs, hp] using [Syn.shift, phasePrecisionFloor,
      subst_gramBudget, subst_separation_precision, unit, pw, subst_ap2]
    let sh (u : PTm n) := Syn.shift u
    let z := pairT (sh M) (pairT (sh p) (sh P))
    let Δ : List (Fm PTm (n+1)) := lt (var 0) (sh M*sh M) :: Γ.map Fm.shift
    have left : Δ ⊢[PRAAx] column (energyMatrix modeBody) (var 0) (fstT (pairT (sh P) z))
        (sndT (pairT (sh P) z)) ≐ column (energyMatrix modeBody) (var 0) (sh P) z := by
      ipra_congr (column (energyMatrix modeBody) (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl _, fst_pair (sh P) z, snd_pair (sh P) z] using [GaussianRationalFubini.subst_column]
    exact distance_congr left.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (normalized_column (sh p) (sh P) (sh M) (var 0) (sh s) hP hM small hi hs hp)
  exact distance_congr (energy_by_pairs modeBody P M (pairT p P) hM).eqSymm (diagonal_fold M P hM)
    (.eqRefl _) (.eqRefl _) close

#print axioms fejer_mean_energy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerMean

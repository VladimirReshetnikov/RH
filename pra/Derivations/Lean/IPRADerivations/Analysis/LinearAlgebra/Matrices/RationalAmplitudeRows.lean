import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionOrigin
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFilteredAmplitudes

/-! # Reading compressed products from a translated amplitude family

At a retained rank, apply the translation law to the origin and
the inverse rank. A positive metric identifies the inverse action
with the metric adjoint. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalIndependentColumns (isometries isometry_at subst_isometries)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalMetricTraceInequalities (rectMetricAdjoint amplitudeLaw adjoint_isometry_left
  isMetricIsometry subst_isMetricIsometry)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U W B K rev : PTm 2}
variable {q p d f G H A m s N i x w V y a b : PTm n}

def amplitudeRows (U W : PTm 2) (G H A m s N x w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 W (var 0) (Syn.shift w)) (sandwich (Syn.shift G) (Syn.shift H)
      (Syn.shift A) (inst2 U (var 0) (Syn.shift x)) (Syn.shift m) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

ipra_subst amplitudeRows [Syn.shift_subst,Syn.subst_shift,subst_sandwich,subst_matEq,subst_inst2]

theorem amplitudeRows_at (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s N x w)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 W i w) (sandwich G H A (inst2 U i x) m s) s s := by
  ipra_elim r at i with [hi] using [amplitudeRows,subst_matEq,subst_inst2,subst_sandwich]

private theorem read_amplitude (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s N x w)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 W i w)
      (matMul (rectMetricAdjoint G H A m s) (matMul (inst2 U i x) A m m s) s m s) s s :=
  matEq_trans (amplitudeRows_at r hi) (matMul_assoc _ _ _ _ _ _ _)

theorem inverse_action (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let j := inst2 (permutation true) zero (pairT i (args q p d f))
    Γ ⊢[PRAAx] matEq (inst2 U j x) (rectMetricAdjoint G G (inst2 U i x) m m) m m := by
  intro j
  let L := rectMetricAdjoint G G (inst2 U i x) m m
  have pos := total_pos d f hq hp
  have pi := permutes_ranks hq hp hi
  have hj := range_at _ _ _ _ pi.andE₂.andE₁ pos
  have inv := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ pos
  have origin := action_origin gs gp iso act pos (permutation_zero hq hp pos)
  have prod := matEq_trans (matEq_symm (action_mul act hi hj))
    (matEq_trans (matEq_of_eq (congrInst2 U inv (.eqRefl _))) origin)
  have left := adjoint_isometry_left (symmetric_positive_nonzero _ _ gs gp) (isometry_at iso hi)
  refine matEq_trans (matEq_symm (matMul_id_left (inst2 U j x) m m)) ?_
  exact matEq_trans (matMul_congr_left _ _ _ _ (matEq_symm left))
    (matEq_trans (matMul_assoc L _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right L m m m prod) (matMul_id_right L m m)))

theorem amplitude_of_covariance (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s (total q p d f) x w)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (cov : Γ ⊢[PRAAx] fiberCovariance W W zero V s (total q p d f) i w w
      (args q p d f) (args q p d f) zero) :
    Γ ⊢[PRAAx] amplitudeLaw G H (inst2 U i x) V A m s := by
  let L := rectMetricAdjoint G H A m s
  have pos := total_pos d f hq hp
  have pi := permutes_ranks hq hp hi
  have hj := range_at _ _ _ _ pi.andE₂.andE₁ pos
  have inv := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ pos
  have origin := action_origin gs gp iso act pos (permutation_zero hq hp pos)
  have at0 := matEq_trans (read_amplitude r pos) (matMul_congr_right L s m s
    (matEq_trans (matMul_congr_left A m m s origin) (matMul_id_left A m s)))
  have atj := matEq_trans (read_amplitude r hj) (matMul_congr_right L s m s
    (matMul_congr_left A m m s (inverse_action hq hp gs gp iso act hi)))
  have e := fiberCovariance_at cov pos (by simp only [inst2,ConciseIPRA.PTm.subst_zero]; exact .eqRefl _)
  have t := fiberCovariance_at cov hj (by simp only [inst2,ConciseIPRA.PTm.subst_zero]; exact .eqRefl _)
  ipra_rw [permutation_zero hq hp hi] at e using [subst_matEq,subst_inst2]
  ipra_rw [inv] at t using [subst_matEq,subst_inst2]
  exact .andI (matEq_trans (matEq_symm (read_amplitude r hi))
      (matEq_trans e (matMul_congr_right V s s s at0)))
    (matEq_trans (matEq_symm at0) (matEq_trans t (matMul_congr_right V s s s atj)))

def translatesBoth (W B : PTm 2) (H s N i w y u : PTm n) :=
  let T := inst2 B i y
  isMetricIsometry H T s ⋏ fiberCovariance W W zero T s N i w w u u zero ⋏
    fiberCovariance B B zero T s N i y y u u zero

ipra_subst translatesBoth [subst_inst2,subst_isMetricIsometry,subst_fiberCovariance]

def filteredTranslations (W B K : PTm 2) (q p d f H s w y a b : PTm n) :=
  let N := total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let v := args (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
  let g (side : Bool) := factorRank side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0)
  Fm.all (lt (var 0) N ⟶ neg (inst2 K (g false) (Syn.shift a) ≐ zero) ⟶
    neg (inst2 K (g true) (Syn.shift b) ≐ zero) ⟶
    translatesBoth W B (Syn.shift H) (Syn.shift s) N (var 0) (Syn.shift w) (Syn.shift y) v)

ipra_subst filteredTranslations [Syn.shift_subst,Syn.subst_shift,subst_total,subst_args,subst_factorRank,
  subst_inst2,subst_translatesBoth]

theorem filtered_amplitudes_of_translations
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m x)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) rev (total q p d f) m x (args q p d f))
    (r : Γ ⊢[PRAAx] amplitudeRows U W G H A m s (total q p d f) x w)
    (h : Γ ⊢[PRAAx] filteredTranslations W B K q p d f H s w y a b) :
    Γ ⊢[PRAAx] filteredAmplitudes zero U B K q p d f G H A m s x y a b := by
  unfold filteredAmplitudes
  ipra_enter [hi,ka,kb] with [hq,hp,gs,gp,iso,act,r] using [subst_symmetric,subst_positivePivots,
    subst_isometries,subst_leftAction,subst_amplitudeRows,subst_total,subst_args,subst_factorRank,
    subst_inst2,subst_amplitudeRow]
  have row := ((h.allOpen.wk3.impE hi).impE ka).impE kb
  exact .andI row.andE₁ (.andI (amplitude_of_covariance hq hp gs gp iso act r hi row.andE₂.andE₁)
    row.andE₂.andE₂)

#print axioms filtered_amplitudes_of_translations
#print axioms inverse_action
#print axioms amplitude_of_covariance

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

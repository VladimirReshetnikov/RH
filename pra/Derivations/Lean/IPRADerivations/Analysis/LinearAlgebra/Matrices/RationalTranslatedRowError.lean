import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedRowError

/-! # Projection of translation discrepancies on a supported fiber

At a fixed group element i, the row with ambient index i·t has
coefficient c(t). Add Yₜ = V Eₜ − Xᵢₜ to that row. The corrected
family now translates exactly on the support of the coefficients.
Contractivity controls the original discrepancy by the mass of Y. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args subst_total subst_args permutation permutes_ranks)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted)
open RationalMatrixFamilies
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel matSub_congr_matEq)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq hsNormSq_congr_matEq)
open RationalSignedPairing (moved moved_at)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y E c tag : PTm 2}
  {q p d f G H V s N i t x y e u w z a D b : PTm n}

namespace RationalMatrixFamilies

def plusRows (Y X : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let yx := sndT (var 1)
  matAdd (inst2 Y (var 0) (fstT yx)) (inst2 X (var 0) (sndT yx)) s s

theorem plusRows_at (Y X : PTm 2) (s x y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (plusRows Y X) t (pairT s (pairT y x)) ≐
      matAdd (inst2 Y t y) (inst2 X t x) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![t,pairT s (pairT y x)] (plusRows Y X) ≐ _
  simp only [plusRows,subst_matAdd,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_matAdd,subst_inst2]

theorem plusRows_split (Y X : PTm 2) (N s x y : PTm n) :
    Γ ⊢[PRAAx] splits (plusRows Y X) Y X N (pairT s (pairT y x)) y x s := by
  unfold splits
  ipra_enter [_ht] using [subst_matEq,subst_matAdd,subst_inst2]
  exact matEq_of_eq (plusRows_at _ _ _ _ _ _)

theorem rowCaps_at (h : Γ ⊢[PRAAx] rowCaps Y G H s N y D b) (ht : Γ ⊢[PRAAx] lt t N) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (inst2 Y t y) s s)) (natCode b) := by
  ipra_elim h at t with [ht] using [rowCaps,subst_rationalLE,subst_multiply,subst_natCode,
    subst_hsNormSq,subst_inst2]

end RationalMatrixFamilies

namespace RationalProjectedEnergy.Regular

def translatedError (X E Y tag : PTm 2) (V s N i x e y u z a : PTm n) :=
  let j := inst2 (permutation false) (var 0) (pairT (Syn.shift i) (Syn.shift u))
  let R := matMul (Syn.shift V) (inst2 E (var 0) (Syn.shift e))
    (Syn.shift s) (Syn.shift s) (Syn.shift s)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 tag (var 0) (Syn.shift z) ≐ Syn.shift a) ⟶
    matEq (inst2 Y (var 0) (Syn.shift y)) (matSub R (inst2 X j (Syn.shift x)) (Syn.shift s)
      (Syn.shift s)) (Syn.shift s) (Syn.shift s))

ipra_subst translatedError [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_matEq,
  subst_matSub,subst_matMul]

theorem translatedError_at (h : Γ ⊢[PRAAx] translatedError X E Y tag V s N i x e y u z a)
    (ht : Γ ⊢[PRAAx] lt t N) (hit : Γ ⊢[PRAAx] inst2 tag t z ≐ a) :
    let j := inst2 (permutation false) t (pairT i u)
    Γ ⊢[PRAAx] matEq (inst2 Y t y)
      (matSub (matMul V (inst2 E t e) s s s) (inst2 X j x) s s) s s := by
  ipra_elim h at t with [ht,hit] using [translatedError,subst_inst2,subst_matEq,subst_matSub,subst_matMul]

theorem corrected_covariance
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (h : Γ ⊢[PRAAx] translatedError X E Y tag V s (total q p d f) i x e y (args q p d f) z a) :
    let B := moved (permutation true) Y
    let l := pairT (pairT i (args q p d f)) y
    Γ ⊢[PRAAx] fiberCovariance (plusRows B X) E tag V s (total q p d f) i
      (pairT s (pairT l x)) e (args q p d f) z a := by
  dsimp only [fiberCovariance]
  ipra_enter [ht,hit] with [hq,hp,hi,h] using [subst_total,subst_args,subst_inst2,
    subst_matEq,subst_matMul,subst_translatedError]
  have back := inverse_at _ _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₂.andE₁ ht
  refine matEq_trans (matEq_of_eq (plusRows_at _ _ _ _ _ _)) ?_
  refine matEq_trans (matAdd_congr_matEq ?_ (matEq_refl _ _ _)) (matAdd_sub_cancel _ _ _ _)
  exact matEq_trans (matEq_of_eq ((moved_at _ _ _ _ _).eqTrans (congrInst2 Y back (.eqRefl _))))
    (translatedError_at h ht hit)

theorem mixed_translation_error
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (support : Γ ⊢[PRAAx] supportedOn c tag (total q p d f) w z a)
    (h : Γ ⊢[PRAAx] translatedError X E Y tag V s (total q p d f) i x e y (args q p d f) z a) :
    let N := total q p d f
    let M := centralKernel c N (args q p d f) w
    Γ ⊢[PRAAx] matEq (matSub (matMul V (weighted c E N w e s) s s s) (mix X M s N x i) s s)
      (mix (moved (permutation true) Y) M s N (pairT (pairT i (args q p d f)) y) i) s s := by
  intro N M
  have tr := translates_of_fiber hq hp hi support (corrected_covariance hq hp hi h)
  have eq := sum_left (permutes_ranks hq hp hi) tr
  refine matEq_trans (matSub_congr_matEq (matEq_symm eq) (matEq_refl _ _ _)) ?_
  exact mix_complement _ _ (plusRows_split _ _ _ _ _ _)

theorem translated_bound
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hH : Γ ⊢[PRAAx] positivePivots H s)
    (support : Γ ⊢[PRAAx] supportedOn c tag (total q p d f) w z a)
    (h : Γ ⊢[PRAAx] translatedError X E Y tag V s (total q p d f) i x e y (args q p d f) z a)
    (bound : Γ ⊢[PRAAx] rowCaps Y G H s (total q p d f) y (total q p d f*D) b) :
    let N := total q p d f
    let M := centralKernel c N (args q p d f) w
    (Γ ⊢[PRAAx] symmetric M N) → (Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N) →
    (Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H
      (matSub (matMul V (weighted c E N w e s) s s s) (mix X M s N x i) s s) s s)) (natCode b)) := by
  intro N M sym idem
  have eq := mixed_translation_error hq hp hi support h
  refine rationalLE_congr (multiply_congr (.eqRefl _) (hsNormSq_congr_matEq (matEq_symm eq)))
    (.eqRefl _) (mix_of_rowCaps gs gp hs hH sym idem hi ?_)
  unfold rowCaps
  ipra_enter [hj] with [bound,hq,hp,hi] using [subst_rowCaps,subst_total,subst_args,subst_inst2,
    subst_rationalLE,subst_multiply,subst_natCode,subst_hsNormSq]
  ipra_rw [moved_at] using [subst_rationalLE,subst_multiply,subst_hsNormSq]
  exact rowCaps_at bound (range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ hj)

#print axioms corrected_covariance
#print axioms mixed_translation_error
#print axioms translated_bound

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis

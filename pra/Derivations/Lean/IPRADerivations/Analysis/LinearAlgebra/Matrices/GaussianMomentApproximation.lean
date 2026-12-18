import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGramCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquaredDefect

/-! # Gaussian second moments before and after approximation

The square of a full family is at most twice the sum of the
approximating and difference squares. All comparisons are performed
in the rational arithmetic of the entries, with no square roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr multiply_add add_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply add)
open RationalEnergyComparison (cancel_scale)
open RationalFiniteSum (sum_monotone termwiseLE subst_term)
open RationalIdentityMetric (sym pivots)
open RationalMatrixAlgebra (identityMat matEq_refl)
open RationalMetricTraceInequalities (hsNormSq_via_defect)
open RationalSumAdditivity (addedBody added_term sum_additive)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)
open SpreadCodedMatrixAlgebra (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def differences (X Y : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let t := sndT (var 1)
  matSub (inst2 X (var 0) (fstT t)) (inst2 Y (var 0) (sndT t)) s s

def differenceData (s x y : PTm n) := pairT s (pairT x y)

ipra_subst differenceData []

theorem differences_at (X Y : PTm 2) (s x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (differences X Y) i (differenceData s x y) ≐
      matSub (inst2 X i x) (inst2 Y i y) s s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,differenceData s x y] (differences X Y) ≐ _
  simp only [differences,subst_matSub,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [differenceData,subst_matSub,subst_inst2]

theorem total_via_difference (X Y s : PTm n) :
    Γ ⊢[PRAAx] rationalLE (total X s s)
      (multiply (natCode two) (add (total Y s s) (total (matSub X Y s s) s s))) := by
  let k := s*two
  have h := matEq_refl (Γ := Γ) (identityMat k) k k
  have a := norm_eq_total h (matEq_refl _ _ _) (coordinates X s s)
  have b := norm_eq_total h (matEq_refl _ _ _) (coordinates Y s s)
  have c := norm_eq_total h (realizes_sub (matEq_refl _ _ _) (matEq_refl _ _ _))
    (coordinates (matSub X Y s s) s s)
  apply cancel_scale Common.one_le_two
  exact rationalLE_congr a (multiply_congr (.eqRefl _) ((add_congr b c).eqTrans
    (multiply_add _ _ _).eqSymm))
    (hsNormSq_via_defect _ _ (sym k) (pivots k) (sym k) (pivots k))

theorem secondMoment_via_difference (X Y : PTm 2) (s N x y : PTm n) :
    let D := differences X Y
    let t := differenceData s x y
    Γ ⊢[PRAAx] rationalLE (secondMoment X s N x)
      (multiply (natCode two) (add (secondMoment Y s N y) (secondMoment D s N t))) := by
  intro D t
  let A := addedBody (levelEnergy Y) (levelEnergy D)
  let u := pairT (pairT s y) (pairT s t)
  refine rationalLE_congr (.eqRefl _) ((sum_homogeneous A N (natCode two) u).eqTrans
    (multiply_congr (.eqRefl _) (sum_additive _ _ _ _ _))) (sum_monotone _ _ _ _ _ ?_)
  unfold termwiseLE u t
  ipra_enter [_hi] using [subst_term,subst_rationalLE,subst_natCode,subst_differenceData]
  unfold A D
  refine rationalLE_congr (levelEnergy_at _ _ _ _).eqSymm
    ((scaled_term _ _ _ _).eqTrans (multiply_congr (.eqRefl _) ((added_term _ _ _ _ _).eqTrans
      (add_congr (levelEnergy_at _ _ _ _) (levelEnergy_at _ _ _ _))))).eqSymm ?_
  ipra_rw [differences_at] using [subst_total,RationalArithmetic.subst_add,
    RationalArithmetic.subst_multiply,subst_rationalLE]
  exact total_via_difference _ _ _

#print axioms differences_at
#print axioms total_via_difference
#print axioms secondMoment_via_difference

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagTraceAgreement
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCharacterTest

/-! # Common shears with equal additive characters

A rational argument of the character is read modulo the integers.
Scaling both descriptions of the same shear preserves the common
image condition. One computed scale therefore recovers exact equality
of the two traces at the adjacent block. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (subMat)
open RationalBlockPartitions (lower)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalCharacterTest (testScale equal_of_scaled_difference)
open RationalDivision (subtract subst_subtract subtract_congr rationalEq_refl)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_eq_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_scale)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B U V d j h w t : PTm n}

theorem scale_shear (s : PTm n) (ok : Γ ⊢[PRAAx] commonShear A B U V d w) :
    Γ ⊢[PRAAx] commonShear A B (scaleMat s U w d) (scaleMat s V w d) d w := by
  have scaled {X Y : PTm n}
      (nil : Γ ⊢[PRAAx] matEq (matMul X Y w d w) (zeroMat w w) w w) :=
    matEq_trans (scaleMat_mul_right s X Y w d w)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) nil)
        (matEq_trans (scaleMat_eq_mul_left _ _ _ _) (matMul_zero_right _ _ _ _)))
  exact .andI (matEq_trans (scaleMat_mul_left s A U d w d)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) ok.andE₁)
      (matEq_symm (scaleMat_mul_left s B V d w d))))
    (.andI (scaled ok.andE₂.andE₁) (scaled ok.andE₂.andE₂))

theorem root_scale (s A U d j h : PTm n) :
    Γ ⊢[PRAAx] rootTrace A (scaleMat s U (j+h) d) d j h ≐ multiply s (rootTrace A U d j h) := by
  let D := subMat A zero (j+h) d h
  have eq := matMul_congr_left D h d h (scaleMat_mul_left (Γ := Γ) s (lower j h) U h (j+h) d)
  exact (matTrace_congr_matEq (matEq_trans eq (scaleMat_mul_right _ _ _ _ _ _))).eqTrans
    (matTrace_scale _ _ _)

def characterAgainst (A B U d j h : PTm n) :=
  Fm.all (commonShear (Syn.shift A) (Syn.shift B) (Syn.shift U) (var 0)
      (Syn.shift d) (Syn.shift j+Syn.shift h) ⟶
    denominatorOf (subtract
      (rootTrace (Syn.shift A) (Syn.shift U) (Syn.shift d) (Syn.shift j) (Syn.shift h))
      (rootTrace (Syn.shift B) (var 0) (Syn.shift d) (Syn.shift j) (Syn.shift h))) ≐ one)

def characterAgreement (A B d j h : PTm n) :=
  Fm.all (characterAgainst (Syn.shift A) (Syn.shift B) (var 0) (Syn.shift d) (Syn.shift j) (Syn.shift h))

ipra_subst characterAgainst [Syn.shift_subst,Syn.subst_shift,subst_commonShear,
  subst_denominatorOf,subst_subtract,subst_rootTrace]
ipra_subst characterAgreement [Syn.shift_subst,Syn.subst_shift,subst_characterAgainst]

theorem character_at (ok : Γ ⊢[PRAAx] characterAgreement A B d j h)
    (same : Γ ⊢[PRAAx] commonShear A B U V d (j+h)) :
    Γ ⊢[PRAAx] denominatorOf (subtract (rootTrace A U d j h) (rootTrace B V d j h)) ≐ one := by
  have row : Γ ⊢[PRAAx] characterAgainst A B U d j h := by
    ipra_elim ok at U using [characterAgreement,subst_characterAgainst]
  ipra_elim row at V with [same] using [characterAgainst,subst_commonShear,
    subst_denominatorOf,subst_subtract,subst_rootTrace]

def characterTest (A B U V d j h : PTm n) :=
  let s := testScale (subtract (rootTrace A U d j h) (rootTrace B V d j h))
  let scaled := fun X Y => rootTrace X (scaleMat s Y (j+h) d) d j h
  denominatorOf (subtract (scaled A U) (scaled B V)) ≐ one

theorem traces_of_test (value : Γ ⊢[PRAAx] characterTest A B U V d j h) :
    Γ ⊢[PRAAx] rationalEq (rootTrace A U d j h) (rootTrace B V d j h) := by
  let s := testScale (subtract (rootTrace A U d j h) (rootTrace B V d j h))
  have eq := subtract_congr (root_scale (Γ := Γ) s A U d j h) (root_scale s B V d j h)
  exact equal_of_scaled_difference ((congrSucc (congrSnd eq)).eqSymm.eqTrans value)

theorem traces_of_character (ok : Γ ⊢[PRAAx] characterAgreement A B d j h)
    (same : Γ ⊢[PRAAx] commonShear A B U V d (j+h)) :
    Γ ⊢[PRAAx] rationalEq (rootTrace A U d j h) (rootTrace B V d j h) := by
  let s := testScale (subtract (rootTrace A U d j h) (rootTrace B V d j h))
  exact traces_of_test (character_at ok (scale_shear s same))

theorem agreement_of_character (ok : Γ ⊢[PRAAx] characterAgreement A B d j h) :
    Γ ⊢[PRAAx] agreement A B d j h := by
  apply agreement_of_traces
  unfold traceAgreement traceAgainst
  ipra_enter [same] with [ok] using [subst_characterAgreement,subst_commonShear,
    subst_rootTrace,subst_rationalEq]
  exact traces_of_character ok same

#print axioms scale_shear
#print axioms root_scale
#print axioms traces_of_test
#print axioms traces_of_character
#print axioms agreement_of_character

end LeanProofs.IPRA.Analysis.RationalTailSystem

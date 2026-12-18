import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankelBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLabelConjugation
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryWeight
import IPRADerivations.Algebra.FiniteFields.Words.CompanionInverse

/-! # Transpose invariance of the primary weight -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (prime_of_test)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid base pos)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open LeanProofs.IPRA.Combinatorics.FrameMoments (subst_alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A d H : PTm n}

theorem primary_tests_transpose (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) :
    let C := companionMatrix p d H
    Γ ⊢[PRAAx] homCount p N d (transpose p N N A) C ≐ homCount p N d A C ⋏
      homSupport p N N d (transpose p N N A) C ≐ homSupport p N N d A C := by
  have hc : Γ ⊢[PRAAx] lt (companionMatrix p d H) (size p d d) := matrix_lt _ h
  have hp := prime_of_test h.andE₁
  ipra_cases (eq_or_ne d one) as [linear,higher] with [h,hp,hc,ha]
  · have r : (d ≐ one) :: Γ ⊢[PRAAx] transpose p d d (companionMatrix p d H) ≐ companionMatrix p d H := by
      ipra_rw [linear] at hc using [subst_size,subst_companionMatrix]
      ipra_rw [linear] using [subst_transpose,subst_companionMatrix]
      exact transpose_one (pos h) hc
    exact homTests_transpose _ hp ha hc (basisChange_unit _ hp.andE₁)
      ((conjugate_unit hp.andE₁ (transpose_lt _ _ _ (pos h))).eqTrans r)
  have g := frameTest_of (matrix_lt _ h) (companion_inverse h (.impI (higher.wk.impE Prf.hyp0.andE₁)))
  have v := companion_self_dual hp.andE₁ h.andE₂.andE₁ hc g (companion_matrix h)
  exact homTests_transpose _ hp ha hc v.andE₁ v.andE₂

theorem primary_transpose (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p N d H (transpose p N N A)) (primaryValue p N d H A) := by
  have r := primary_tests_transpose h ha
  have e := homDimension_eq h (r.andE₁.eqTrans (homCount_dimension _ _ h))
  unfold primaryValue primarySupport
  ipra_rw [e,r.andE₂] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,subst_alternatingProduct]
  exact ZT.derive rfl

#print axioms primary_tests_transpose
#print axioms primary_transpose

end LeanProofs.IPRA.Algebra.FiniteFields

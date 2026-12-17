import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIntegralFrame

/-! # Equality of the two numerical invariants of a frame

Rational matrix equality suffices. The determinant is already in normal
form, so its numerator agrees even without an integrality hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis

open_ipra
open RationalBlockTriangular (matEq_hcatMat matEq_vcatMat)
open RationalDivision (recode_eq_of_rationalEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalNormalForm (normalize_fixed_point)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_well_formed)
open RationalStarAlgebraTraceForm (starAdjoint)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B M P R S b t h u v : PTm n}

theorem RationalMatrixAlgebra.determinant_code_eq (eq : Γ ⊢[PRAAx] matEq A B b b) :
    Γ ⊢[PRAAx] determinant A b ≐ determinant B b :=
  (normalize_fixed_point _ (determinant_well_formed A b)).eqSymm.eqTrans
    ((recode_eq_of_rationalEq (determinant_congr_matEq A B b eq)).eqTrans
      (normalize_fixed_point _ (determinant_well_formed B b)))

theorem RationalStarAlgebraTraceForm.starAdjoint_congr_matEq (T : PTm n)
    (eq : Γ ⊢[PRAAx] matEq A B (u*h) (v*h)) :
    Γ ⊢[PRAAx] matEq (starAdjoint T A u v h) (starAdjoint T B u v h) (v*h) (u*h) :=
  matMul_congr_right _ _ _ _ (matMul_congr_left _ _ _ _ (transpose_congr_matEq eq))

namespace PairedDiscriminants.TracePair

theorem productMinor_congr (eq : Γ ⊢[PRAAx] matEq M R ((t+one)*h) ((t+one)*h)) :
    Γ ⊢[PRAAx] productMinor M t h ≐ productMinor R t h := by
  unfold productMinor
  ipra_congr (magnitude (var 0) : PTm 1) with [determinant_code_eq eq] using [subst_magnitude]

theorem frameTerm_congr (N : PTm n)
    (eq : Γ ⊢[PRAAx] matEq M R ((t+one)*h) ((t+one)*h))
    (adj : Γ ⊢[PRAAx] matEq P S ((t+one)*h) ((t+one)*h)) :
    Γ ⊢[PRAAx] frameTerm M P N t h ≐ frameTerm R S N t h := by
  let X := RationalCoupled.corner (RationalBlockTriangular.matNeg (RationalBorderScale.border N h) h h) (t*h) h
  have xx := matEq_refl (Γ := Γ) X ((t+one)*h) ((t+one)*h)
  have det := determinant_code_eq (matEq_vcatMat (matEq_hcatMat eq xx) (matEq_hcatMat xx adj))
  have root {x y : PTm n} (hxy : Γ ⊢[PRAAx] x ≐ y) :
      Γ ⊢[PRAAx] isqrt (magnitude x) ≐ isqrt (magnitude y) := by
    ipra_congr (isqrt (magnitude (var 0)) : PTm 1) with [hxy] using [subst_magnitude]
  exact root det

#print axioms productMinor_congr
#print axioms frameTerm_congr

end PairedDiscriminants.TracePair
end LeanProofs.IPRA.Analysis

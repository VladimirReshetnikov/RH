import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicAdjointVector
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTargetGrid

/-! # Recovering the adjoint tile from the original unit column

The inverse-power matrix fixes the first standard column. Consequently
the right conjugation in C D C drops out on the unit. The left one
acts on the coefficient vector of the transposed entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicPowerColumn (baseTable cyclotomic_algebra)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalQuadratic (conjugation_factors fixed_even_column actionGrid respectsCompanion)
open RationalStarAlgebraTraceForm (colOfMat stdCol subst_stdCol matMul_stdCol
  regRep_stdCol isRatAlg_leftUnit)
open RationalTensorPower (leftTensor_first)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

namespace CyclotomicPowerMatrix

theorem inverse_powers_unit (hp : Γ ⊢[PRAAx] le one P) :
    let m := phi P
    Γ ⊢[PRAAx] matEq (matMul (rationalInversePowers P) (stdCol m zero) m m one)
      (stdCol m zero) m one := by
  have hz : Γ ⊢[PRAAx] lt zero (phi P) := phi_positive hp
  have e := matEq_trans (matEq_symm (regRep_stdCol (baseTable P) (phi P) zero hz))
    (isRatAlg_leftUnit (cyclotomic_algebra hp).andE₁)
  exact ipra_chain matEq_trans [matEq_symm (matMul_id_left _ (phi P) one),
    matMul_congr_left _ _ _ _ (matEq_symm e), inverse_basis_column hp hz]

theorem paired_conjugation_unit (hp : Γ ⊢[PRAAx] le one P) :
    let m := phi P*two
    Γ ⊢[PRAAx] matEq (matMul (pairedConjugation P) (stdCol m zero) m m one)
      (stdCol m zero) m one := by
  have hz : Γ ⊢[PRAAx] lt zero (phi P) := phi_positive hp
  have g := fixed_even_column hz
  have h := leftTensor_first hz Common.one_le_two (inverse_powers_unit hp)
  ipra_rw [zero_mul] at g using [subst_matEq,subst_matMul,subst_stdCol]
  ipra_rw [zero_mul] at h using [subst_matEq,subst_stdCol]
  have e := conjugation_factors (S := rationalInversePowers P) (m := phi P)
    (matEq_refl (Γ := Γ) (pairedConjugation P) _ _)
  exact ipra_chain matEq_trans [matMul_congr_left _ _ _ _ e, matMul_replace_right _ _ g, h]

#print axioms inverse_powers_unit
#print axioms paired_conjugation_unit

end CyclotomicPowerMatrix

namespace CyclotomicFrame

open CyclotomicPowerMatrix (pairedConjugation paired_conjugation_unit)

variable {U x j W D t : PTm n} {order size : PTm 2}

theorem adjoint_column (A : QBody) (p i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U)
    (pair : let m := phi P*two; let C := pairedConjugation P
            Γ ⊢[PRAAx] matEq W (matMul C (matMul D C m m m) m m m) m m)
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (phi P*two))
      (A.rowVector (phi P) (pairT p x) (j*U+i)) (phi P*two) one) :
    Γ ⊢[PRAAx] matEq (colOfMat W zero (phi P*two))
      ((adjoint A order size).rowVector (phi P) (pairT p x) (i*U+j)) (phi P*two) one := by
  let m := phi P*two
  have hz : Γ ⊢[PRAAx] lt zero m := Common.one_le_mul _ _ (phi_positive hp) Common.one_le_two
  have a := matEq_trans (matMul_replace_right D m (paired_conjugation_unit hp))
    (matEq_trans (matMul_stdCol D m m zero hz) first)
  exact ipra_chain matEq_trans [matEq_symm (matMul_stdCol W m m zero hz),
    matMul_congr_left _ _ _ _ pair, matMul_replace_right (pairedConjugation P) m a,
    adjoint_vector A p i ho hu hj]

theorem adjoint_tile_grid (A : QBody) (V p i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U)
    (gen : Γ ⊢[PRAAx] commutes W (baseLift P one) (phi P*two))
    (quad : Γ ⊢[PRAAx] respectsCompanion W t (phi P) (phi P))
    (pair : let m := phi P*two; let C := pairedConjugation P
            Γ ⊢[PRAAx] matEq W (matMul C (matMul D C m m m) m m m) m m)
    (first : Γ ⊢[PRAAx] matEq (colOfMat D zero (phi P*two))
      (A.rowVector (phi P) (pairT p x) (j*U+i)) (phi P*two) one) :
    Γ ⊢[PRAAx] actionGrid (QBody.tile (target (adjoint A order size))) (-ZT.ofNat t) (ZT.ofNat one)
      W (targetTileArgs P U V x p i j) (phi P) (phi P) :=
  target_tile_grid _ U V x p i j hp gen quad (adjoint_column A p i hp ho hu hj pair first)

#print axioms adjoint_column
#print axioms adjoint_tile_grid

end CyclotomicFrame
end LeanProofs.IPRA.Analysis

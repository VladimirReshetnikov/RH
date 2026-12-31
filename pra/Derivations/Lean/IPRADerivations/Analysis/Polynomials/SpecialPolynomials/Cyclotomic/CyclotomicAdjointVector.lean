import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticConjugationVector
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBlockAdjoint
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicQuadraticConjugation

/-! # The cyclotomic adjoint on interleaved coefficient vectors

The vector of entry (i,j) of the adjoint is the paired conjugation
matrix applied to the vector of entry (j,i). The inverse-power matrix
has scalar entries, so its action is independent of the quadratic
constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.CyclotomicFrame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open CyclotomicPowerMatrix (pairedConjugation subst_pairedConjugation rationalInversePowers
  inverse_powers_grid)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalDivision (rationalEq_trans)
open RationalKroneckerProduct (kron_quo_lt separate_factors)
open RationalMatrixAlgebra
open RationalQuadratic (conjugation action_on_conjugated_vector)
open RationalSignedInteger (normalize_one_congr)
open RationalTwoByTwo (high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P U x j h : PTm n} {order size : PTm 2}

theorem adjoint_vector_at (A : QBody) (p i : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U) (hh : Γ ⊢[PRAAx] lt h (phi P)) :
    let m := phi P
    let D := matMul (pairedConjugation P) (A.rowVector m (pairT p x) (j*U+i)) (m*two) (m*two) one
    let V := (adjoint A order size).rowVector m (pairT p x) (i*U+j)
    Γ ⊢[PRAAx] rationalEq (cell D (h*two) zero) (cell V (h*two) zero) ⋏
      rationalEq (cell D (h*two+one) zero) (cell V (h*two+one) zero) := by
  dsimp only
  let a := -ZT.ofNat (zero : PTm n)
  have e := adjoint_power A order size a P U x p i j h ho hu hj
  have w := (adjoint A order size).row_vector_at (phi P) (pairT p x) (i*U+j) h hh
  have v := action_on_conjugated_vector (t := zero) A (j*U+i) (pairT p x)
    (inverse_powers_grid a (ZT.ofNat one) P) hh
  have d := matEq_trans (matMul_congr_left (A.rowVector (phi P) (pairT p x) (j*U+i))
    (phi P*two) (phi P*two) one (matEq_symm (separate_factors (Γ := Γ)
      (rationalInversePowers P) conjugation (phi P) (phi P) two))) (matMul_assoc _ _ _ _ _ _ _)
  exact .andI
    (rationalEq_trans (matEq_at d (Order.mul_lt_mul_right Common.one_le_two hh) (le_refl one))
      (rationalEq_congr (.eqRefl _) ((normalize_one_congr e.andE₁).eqSymm.eqTrans w.andE₁.eqSymm) v.andE₁))
    (rationalEq_trans (matEq_at d (Order.mul_add_lt_mul hh high) (le_refl one))
      (rationalEq_congr (.eqRefl _) ((normalize_one_congr e.andE₂).eqSymm.eqTrans w.andE₂.eqSymm) v.andE₂))

theorem adjoint_vector (A : QBody) (p i : PTm n)
    (ho : Γ ⊢[PRAAx] inst2 order zero x ≐ P) (hu : Γ ⊢[PRAAx] inst2 size zero x ≐ U)
    (hj : Γ ⊢[PRAAx] lt j U) :
    let m := phi P
    Γ ⊢[PRAAx] matEq
      (matMul (pairedConjugation P) (A.rowVector m (pairT p x) (j*U+i)) (m*two) (m*two) one)
      ((adjoint A order size).rowVector m (pairT p x) (i*U+j)) (m*two) one := by
  dsimp only
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [ho,hu,hj] using [subst_inst2,subst_rationalEq,subst_cell,subst_matMul,
    subst_pairedConjugation,phi,subst_pairT,QBody.subst_rowVector]
  ipra_scope [u,z] sh _
  have v := adjoint_vector_at A (sh p) (sh i) ho hu hj (kron_quo_lt hr)
  ipra_rw [Order.eq_zero_of_lt_one hc,BlockCoordinates.coordinate u two Common.one_le_two]
    using [subst_rationalEq,subst_cell]
  ipra_rcases bit_of_lt_two (div_mod_at (x := u) Common.two_pos).andE₂ as l | r with [v]
  · ipra_rw [l,add_zero] using [subst_rationalEq,subst_cell]
    exact v.andE₁
  · ipra_rw [r] using [subst_rationalEq,subst_cell]
    exact v.andE₂

#print axioms adjoint_vector_at
#print axioms adjoint_vector

end LeanProofs.IPRA.Analysis.CyclotomicFrame

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComplexSimilarity

/-! # Support of a complex scalar action

Multiplication by a complex scalar only mixes the two real coordinates
of one complex coordinate. A matrix assigned to both rows of each pair
therefore agrees at the endpoints of every nonzero entry. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra

open GaussianPolynomialDeterminantTerms (cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalDivision (multiply_zero_left rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalKroneckerProduct (matKron matKron_at kron_quo_lt)
open RationalMatrixAlgebra (identityMat identityMat_off matEq matEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem identity_tensor_support (P : PTm n) {i j s u v : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (s*u)) (hj : Γ ⊢[PRAAx] lt j (s*v)) :
    Γ ⊢[PRAAx] rationalEq (cell (matKron (identityMat s) P s s u v) i j) scalarZero ⋎
      (quo i u ≐ quo j v) := by
  ipra_cases eq_or_ne (quo i u) (quo j v) as [same,ne] with [hi,hj]
  · exact .orI₂ same
  · have off := identityMat_off s _ _ (kron_quo_lt hi) (kron_quo_lt hj) ne
    have read := matKron_at (identityMat s) P s s u v i j hi hj
    exact .orI₁ (rationalEq_of_eq (read.eqTrans
      ((multiply_congr off (.eqRefl _)).eqTrans (multiply_zero_left _))))

theorem scalarAction_support (a b : PTm n) {i j s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (s*two)) (hj : Γ ⊢[PRAAx] lt j (s*two)) :
    Γ ⊢[PRAAx] rationalEq (cell (scalarAction a b s) i j) scalarZero ⋎ (quo i two ≐ quo j two) :=
  identity_tensor_support (scalarPlane a b) hi hj

def repeatRows (S : PTm 2) : PTm 2 := inst2 S (quo (var 0) two) (var 1)

theorem repeatRows_at (S : PTm 2) (i x : PTm n) :
    inst2 (repeatRows S) i x = inst2 S (quo i two) x := by
  change Syn.subst ![i,x] (repeatRows S) = _
  simp only [repeatRows,subst_inst2,quo,subst_ap2,InductTactics.subst_two,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem repeated_at (a b x r d : PTm n) (S : PTm 2) {i j s : PTm n}
    (hi : Γ ⊢[PRAAx] lt i (s*two)) (hj : Γ ⊢[PRAAx] lt j (s*two)) :
    Γ ⊢[PRAAx] rationalEq (cell (scalarAction a b s) i j) scalarZero ⋎
      matEq (inst2 (repeatRows S) j x) (inst2 (repeatRows S) i x) r d := by
  rw [repeatRows_at,repeatRows_at]
  ipra_cases scalarAction_support a b hi hj as [z,same]
  · exact .orI₁ z
  · exact .orI₂ (matEq_of_eq (congrInst2 S same.eqSymm (.eqRefl x)))

#print axioms identity_tensor_support
#print axioms scalarAction_support
#print axioms repeatRows_at
#print axioms repeated_at

end LeanProofs.IPRA.Analysis.RationalRealification

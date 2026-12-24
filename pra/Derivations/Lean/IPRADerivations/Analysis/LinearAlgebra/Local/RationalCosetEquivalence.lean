import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetShift

/-! # A complete lattice coset invariant

A translate X = Y + A T has the same label as Y. Find the residue
word at the position prescribed by Y and the shifted coordinates.
Recovering its position from the residues of X identifies the labels. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLatticeBox (readRect_integer)

open RationalIntegralBlocks (integer_add)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X Y T W : PTm n}

theorem code_eq_of_difference (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (it : Γ ⊢[PRAAx] integerRect T d one)
    (diff : Γ ⊢[PRAAx] matEq (matSub X Y d one) (matMul A T d d one) d one) :
    Γ ⊢[PRAAx] code A d X ≐ code A d Y := by
  have iu := lift_integer ia nz ix
  have iv := integer_add (lift_integer ia nz iy) it
  have h := hit ia nz hd iy iv
  have same := shifted_residue ia nz hd (readRect_integer _ _ _ _) ix iy it diff h.andE₂
  have found := key_of_hit nz h same
  exact (unpack ia nz hd iu iv ((key_of_residue ia nz hd ix).eqSymm.eqTrans found)).andE₁

theorem code_iff (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] Fm.iff (code A d X ≐ code A d Y) (congruent A d X Y) :=
  Prf.iffI (.impI (collision ia.wk nz.wk ix.wk iy.wk Prf.hyp0))
    (.impI (code_eq_of_difference ia.wk nz.wk hd.wk ix.wk iy.wk
      (T := witness A d X Y) Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms code_eq_of_difference
#print axioms code_iff

end LeanProofs.IPRA.Analysis.RationalCosetCode

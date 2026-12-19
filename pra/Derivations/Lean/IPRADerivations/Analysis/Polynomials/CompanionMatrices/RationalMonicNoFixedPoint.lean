import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCyclicAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyNonzero
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicFixedColumn

/-! # Fixed vectors of multiplication in a monic field

If U fixes a nonzero column, the corresponding polynomial gives
an invertible multiplication matrix B. Equality on that first
column gives UB = B and hence U = I.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalRankNullityCriterion (rank rank_bound)
open RationalColumnComposition (first equal join restrict at_first)
open RationalCyclicAction (difference fixed_column fixed_invertible matEq_of_lift)
open RationalMatrixAlgebra
open RationalMonicAction (action)
open RationalMonicDomain (domain)
open RationalMonicFamilyProduct (nonzero_norm)
open RationalMonicKernel (polynomial)
open RationalMonicQuotient (same_of_first)
open RationalMonicRepresentation (represented first_column)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open RationalNullColumn (column deficient)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSquareComposition (lift same trans symm)
open RationalScalarRows (shaped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G m : PTm n}

private theorem reverse {A B : PTm n} (h : Γ ⊢[PRAAx] first A B m) :
    Γ ⊢[PRAAx] first B A m := by
  unfold first equal
  ipra_enter [hi] with [h]
  exact (at_first h hi).eqSymm

private theorem fixed_polynomial (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] deficient (difference (multiplicationMatrix F G m) m) m) :
    let U := multiplicationMatrix F G m
    let Y := polynomial (difference U m) m
    Γ ⊢[PRAAx] same (action F (productRemainder F G Y m) m) (action F Y m) m := by
  let U := multiplicationMatrix F G m
  let C := column (difference U m) m
  let Y := polynomial (difference U m) m
  have rep := RationalSquareComposition.compose (symm (represented F G m hm hf hg))
    (RationalSquareComposition.refl (action F Y m) m)
  have read := first_column (Γ := Γ) F C m
  have left := restrict (RationalMonicAction.product F G Y m hm len hf)
  have right := RationalColumnComposition.compose (lift U m) read
  exact same_of_first F (productRemainder F G Y m) Y m hm
    (join left (join (restrict rep) (join right (join (fixed_column h) (reverse read)))))

private theorem matEq_of_same_action {A B X Y : PTm n}
    (ha : Γ ⊢[PRAAx] same (lift A m) X m) (hb : Γ ⊢[PRAAx] same (lift B m) Y m)
    (h : Γ ⊢[PRAAx] same X Y m) : Γ ⊢[PRAAx] matEq A B m m :=
  matEq_of_lift (A := A) (B := B) (m := m) (trans (trans ha h) (symm hb))

theorem identity_of_fixed (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (field : Γ ⊢[PRAAx] domain F m)
    (h : Γ ⊢[PRAAx] deficient (difference (multiplicationMatrix F G m) m) m) :
    Γ ⊢[PRAAx] matEq (multiplicationMatrix F G m) (identityMat m) m m := by
  let U := multiplicationMatrix F G m
  let Y := polynomial (difference U m) m
  let W := productRemainder F G Y m
  have hy : Γ ⊢[PRAAx] rowShape Y m zero := shaped _ _
  have nz := nonzero_norm F Y m hm len hf hy field (RationalMonicKernel.nonzero _ _ h)
  have hw := represented F W m hm hf (product_remainder_shape F G Y m)
  have hb := represented F Y m hm hf hy
  have eq := matEq_of_same_action (A := multiplicationMatrix F W m)
    (B := multiplicationMatrix F Y m) (X := action F W m) (Y := action F Y m) (m := m)
    hw hb (fixed_polynomial hm len hf hg h)
  have product := product_action hm len hf hg hy
  exact fixed_invertible (matEq_trans (matEq_symm product) eq) nz

theorem difference_nonzero (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (field : Γ ⊢[PRAAx] domain F m)
    (h : Γ ⊢[PRAAx] neg (matEq (multiplicationMatrix F G m) (identityMat m) m m)) :
    Γ ⊢[PRAAx] nonzero (determinant (difference (multiplicationMatrix F G m) m) m) := by
  let A := difference (multiplicationMatrix F G m) m
  ipra_cases (lt_or_le (rank (lift A m) m m) m) as [bad,good] with [hm,len,hf,hg,field,h]
  · exact .botE _ (h.impE (identity_of_fixed hm len hf hg field bad))
  · exact RationalDeterminantAction.det_nonzero (A := A) (m := m)
      (le_antisymm (rank_bound _ _ _) good)

#print axioms identity_of_fixed
#print axioms difference_nonzero

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

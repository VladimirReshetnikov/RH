import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankOrigin

/-! # A regular kernel supported at the identity

Apply a matrix to the copy indices independently at each group element.
The relative position is the identity exactly when the two group elements
coincide, so the resulting operator is the Kronecker product with the
identity on the group. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation permutes_ranks permutation_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (inverse_at)
open RationalPermutationSum (permutes)
open RationalMatrixAlgebra
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarOne subst_scalarZero)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalKroneckerProduct (matKron subst_matKron matKron_at)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {q p d f m k i j : PTm n}

def delta : PTm 2 :=
  let a := var 0
  multiply (cell (var 1) (fstT a) (fstT (sndT a)))
    (condVal (isEq zero (sndT (sndT a))) scalarOne scalarZero)

theorem eval_delta (V i j g : PTm n) :
    Γ ⊢[PRAAx] inst2 delta (pairT i (pairT j g)) V ≐
      multiply (cell V i j) (condVal (isEq zero g) scalarOne scalarZero) := by
  ipra_eval [delta,subst_multiply,subst_cell,subst_condVal,subst_isEq,subst_scalarOne,subst_scalarZero]

private theorem relative_bit {a b : PTm 2} {N z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes a b N z) (origin : Γ ⊢[PRAAx] inst2 a zero z ≐ i)
    (pos : Γ ⊢[PRAAx] le one N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] isEq zero (inst2 b j z) ≐ isEq i j := by
  have left := inverse_at a b N z zero perm.andE₂.andE₂.andE₁ pos
  have right := inverse_at b a N z j perm.andE₂.andE₂.andE₂ hj
  ipra_cases (eq_or_ne i j) as [eq,ne] with [origin,left,right]
  · have hit := left.eqSymm.eqTrans (congrInst2 b (origin.eqTrans eq) (.eqRefl z))
    exact (isEq_of_eq hit).eqTrans (isEq_of_eq eq).eqSymm
  · refine (isEq_of_ne ?_).eqTrans (isEq_of_ne ne).eqSymm
    ipra_enter [h] with [origin,right,ne]
    exact ne.impE (origin.eqSymm.eqTrans ((congrInst2 a h (.eqRefl z)).eqTrans right))

theorem kernel_delta_cell (V : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (m*total q p d f)) (hj : Γ ⊢[PRAAx] lt j (k*total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] cell (kernel delta m k N (args q p d f) V) i j ≐
      cell (matKron V (identityMat N) m k N N) i j := by
  intro N
  have pos := total_pos d f hq hp
  have ri := (div_mod_at (x := i) (Common.pos_of_one_le pos)).andE₂
  have rj := (div_mod_at (x := j) (Common.pos_of_one_le pos)).andE₂
  have bit := relative_bit (permutes_ranks hq hp ri) (permutation_zero hq hp ri) pos rj
  refine (kernel_at delta _ V hi hj).eqTrans ((eval_delta V _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (matKron_at V _ m k N N i j hi hj).eqSymm
  exact multiply_congr (.eqRefl _)
    ((condVal_congr bit (.eqRefl _) (.eqRefl _)).eqTrans (identityMat_at N _ _ ri rj).eqSymm)

theorem kernel_delta (V m k d f : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] matEq (kernel delta m k N (args q p d f) V)
      (matKron V (identityMat N) m k N N) (m*N) (k*N) := by
  dsimp only [matEq,matEqRow]
  ipra_enter [hi,hj] with [hq,hp] using [subst_rationalEq,subst_cell,subst_kernel,
    subst_matKron,subst_identityMat,subst_total,subst_args]
  exact rationalEq_of_eq (kernel_delta_cell _ hq hp hi hj)

#print axioms eval_delta
#print axioms kernel_delta_cell
#print axioms kernel_delta

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCoefficients

/-! # Recovering a weighted action from regular traces

Use one copy of the regular representation to compute the weights.
The original target may be an arbitrary representation and can have
different multiplicities from the regular one. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args total_pos permutation)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArgmin (subst_rationalEq)
open RationalCyclicAction (traceExpansion translatedDiagonals trace_expansion_of_diagonal)
open RationalDivision (reciprocal_congr rationalEq_of_eq)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra (matEq matEq_refl matEq_trans subst_matMul)
open RationalMatrixAverages (weighted)
open RationalMatrixTraceAndProjectors (constantDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {c U : PTm 2} {q p d f M w m P y : PTm n}

theorem diagonal_law (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (law : Γ ⊢[PRAAx] coefficientLaw c M (total q p d f) (args q p d f) w) :
    let N := total q p d f
    Γ ⊢[PRAAx] translatedDiagonals (action (permutation true)) c M (one*N) N
      (data one N (args q p d f)) w := by
  dsimp only [translatedDiagonals,constantDiagonal]
  ipra_enter [hg,ht] with [hq,hp,law] using [subst_coefficientLaw,subst_total,subst_args,
    subst_rationalEq,subst_cell,subst_matMul,subst_inst2,subst_data]
  exact translated_diagonal hq hp law hg ht

theorem trace_expansion (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (law : Γ ⊢[PRAAx] coefficientLaw c M (total q p d f) (args q p d f) w)
    (eq : Γ ⊢[PRAAx] matEq P (weighted c U (total q p d f) w y m) m m) :
    let N := total q p d f
    Γ ⊢[PRAAx] traceExpansion U (action (permutation true)) P M (natCode N) m (one*N) N y
      (data one N (args q p d f)) := by
  intro N
  have hk := le_congr (.eqRefl _) (one_mul _).eqSymm (total_pos d f hq hp)
  exact matEq_trans (trace_expansion_of_diagonal hk (diagonal_law hq hp law) eq)
    (scaleMat_congr_matEq (rationalEq_of_eq (reciprocal_congr (natCode_congr (one_mul N))))
      (matEq_refl _ _ _))

#print axioms trace_expansion

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

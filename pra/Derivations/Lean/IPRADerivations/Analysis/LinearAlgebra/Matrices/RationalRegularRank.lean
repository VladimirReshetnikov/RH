import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularUnit
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper

/-! # Rank and the identity coefficient of a regular kernel

An idempotent with constant diagonal has rank equal to the dimension
times that diagonal entry. Comparing rank fractions allows an estimate
for a single factor to be used on a product group. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE subst_rationalEq eq_le)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalEnergyComparison (rescale_upper)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (constantDiagonal trace_constant matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N G t x : PTm n}

namespace RationalIdempotentBasis

theorem diagonal_rank (h : Γ ⊢[PRAAx] idempotent M N)
    (diag : Γ ⊢[PRAAx] constantDiagonal M N x) :
    Γ ⊢[PRAAx] multiply (natCode N) x ≐ natCode (rank M N) :=
  (trace_constant diag).eqSymm.eqTrans (trace h)

/-- A space of relative dimension at least t/G disjoint from the image
leaves at most (G−t)/G of the identity coefficient. -/
theorem diagonal_of_disjoint (hn : Γ ⊢[PRAAx] le one N)
    (tr : Γ ⊢[PRAAx] multiply (natCode N) x ≐ natCode (rank M N))
    (bound : Γ ⊢[PRAAx] le (G*rank M N + N*t) (N*G)) :
    Γ ⊢[PRAAx] le (monus G t + t) G ⋏
      rationalLE (multiply (natCode G) x) (natCode (monus G t)) := by
  have fit : Γ ⊢[PRAAx] le t G := Common.mul_cancel_le hn (by ipra_le! with [bound])
  have e := eq_add_of_le fit
  refine .andI (by ipra_le! with [e]) (rescale_upper hn ?_ (eq_le (rationalEq_of_eq tr)))
  ipra_le sl bound with 𝔞 N * natEq e

end RationalIdempotentBasis

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total subst_args subst_total relative_self total_pos)
open RationalIdempotentBasis (rank diagonal_of_disjoint)

variable {q p d f w : PTm n} {c : PTm 2}

theorem centralKernel_diagonal (c : PTm 2) (d f w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p) :
    let N := total q p d f
    Γ ⊢[PRAAx] constantDiagonal (centralKernel c N (args q p d f) w) N (inst2 c zero w) := by
  unfold constantDiagonal
  ipra_enter [hi] with [hq,hp] using [subst_total,subst_args,subst_cell,subst_centralKernel,
    subst_inst2,subst_rationalEq]
  exact rationalEq_of_eq ((centralKernel_at c _ _ hi hi).eqTrans
    (congrInst2 c (relative_self hq hp hi) (.eqRefl _)))

theorem kernel_rank (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] idempotent M (total q p d f))
    (model : Γ ⊢[PRAAx] matEq M (centralKernel c (total q p d f) (args q p d f) w)
      (total q p d f) (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] multiply (natCode N) (inst2 c zero w) ≐ natCode (rank M N) :=
  (trace_constant (centralKernel_diagonal c d f w hq hp)).eqSymm.eqTrans
    ((matTrace_congr_matEq model).eqSymm.eqTrans (RationalIdempotentBasis.trace h))

theorem coefficient_of_disjoint (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] idempotent M (total q p d f))
    (model : Γ ⊢[PRAAx] matEq M (centralKernel c (total q p d f) (args q p d f) w)
      (total q p d f) (total q p d f)) :
    let N := total q p d f
    (Γ ⊢[PRAAx] le (G*rank M N + N*t) (N*G)) →
    (Γ ⊢[PRAAx] le (monus G t + t) G ⋏
      rationalLE (multiply (natCode G) (inst2 c zero w)) (natCode (monus G t))) :=
  diagonal_of_disjoint (total_pos d f hq hp) (kernel_rank hq hp h model)

#print axioms RationalIdempotentBasis.diagonal_rank
#print axioms RationalIdempotentBasis.diagonal_of_disjoint
#print axioms centralKernel_diagonal
#print axioms kernel_rank
#print axioms coefficient_of_disjoint

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis

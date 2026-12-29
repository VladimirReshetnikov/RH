import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalTestMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedGramRows

/-! # Every translate of a radical sum lies in the test row space

The Gram sum combines all proper widths. A vector in its kernel
has zero energy at each width and hence at each individual translate.
The rows of that translate therefore factor through the common test. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalInnerInverse (inRows kernel_zero factor_zero)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (rowEnergy subst_rowEnergy zero_of_rowEnergy_gram
  rowEnergy_of_kill energiesNonnegative rowEnergy_le_sum)
open RationalProjectedEnergy (orbitGram_nonneg translatedGram_le)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d b g : PTm n}

theorem widthGram_energies (p d V : PTm n) :
    Γ ⊢[PRAAx] energiesNonnegative radicalWidthBody (pred d) (pairT p d) V (Tuple.total p d one) := by
  unfold energiesNonnegative
  ipra_enter [_hi] using [subst_rationalLE,subst_scalarZero,subst_rowEnergy,subst_inst2,subst_pairT,
    Tuple.subst_total]
  ipra_rw [radicalWidthBody_at] using [subst_rationalLE,subst_rowEnergy]
  exact orbitGram_nonneg tupleAction _ _ _ _ _

theorem widthGram_le (p V : PTm n) (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d) :
    let m := Tuple.total p d one
    Γ ⊢[PRAAx] rationalLE (rowEnergy (widthGram p d b) V m) (rowEnergy (radicalGram p d) V m) := by
  have a := Common.pos_of_one_le hl
  have z := Common.pos_of_one_le (le_trans hl (le_of_lt hb))
  have i : Γ ⊢[PRAAx] lt (pred b) (pred d) := Common.le_of_lt_succ (lt_congr a z hb)
  have e := rowEnergy_le_sum (widthGram_energies p d V) i
  ipra_rw [radicalWidthBody_at,a.eqSymm] at e using [subst_rationalLE,subst_rowEnergy,subst_widthGram]
  exact e

def radicalTranslate (p d b g : PTm n) :=
  let m := Tuple.total p d one
  let U := inst2 tupleAction g (pairT m (Tuple.args p d one))
  matMul (radicalMatrixSum p d b) U m m m

ipra_subst radicalTranslate [RationalMatrixAlgebra.subst_matMul,subst_radicalMatrixSum,subst_inst2,
  subst_pairT,Tuple.subst_total,Tuple.subst_args]

theorem radicalTranslate_rows {p : PTm n} (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b d)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p d one)) :
    let m := Tuple.total p d one
    Γ ⊢[PRAAx] inRows (radicalGram p d) (radicalTranslate p d b g) m m m := by
  let m := Tuple.total p d one
  have z := rowEnergy_of_kill (Γ := Γ) (kernel_zero (radicalGram p d) m m)
  have c := transitive (widthGram_le p _ hl hb) z
  have r := translatedGram_le tupleAction (radicalMatrixSum p d b) m (pairT m (Tuple.args p d one))
    (RationalInnerInverse.kernel (radicalGram p d) m m) hg
  exact factor_zero (zero_of_rowEnergy_gram (transitive r c))

#print axioms widthGram_le
#print axioms radicalTranslate_rows

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotMixedMoments
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedPowerTables

/-! # Testing paired generators on the selected coordinates

Weight the full action before applying the two readers. This leaves
a single condition on the two generator families independent of
powers and symmetrization degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1620000
set_option maxRecDepth 26100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open RationalFiberSum (columnWeight)
open RationalInvariantSubspace (restrict subst_restrict)
open RationalMatrixAverages (characters subst_characters weighted subst_weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U V c D E F : PTm 2}
  {q p d f a b B L m G A T B' L' h H A' S K x y z w u v j r t W : PTm n}

def markedWeights (q p d f a j r t W : PTm n) :=
  weighted columnWeight slotActions (Tuple.total q d one) W (slotArgs q p d f j r t a zero)
    (a*Simultaneous.total q p d f)

def markedRestriction (q p d f a B L m j r t W : PTm n) :=
  restrict B L (markedWeights q p d f a j r t W) (a*Simultaneous.total q p d f) m

ipra_subst markedWeights [subst_weighted,subst_slotArgs,Simultaneous.subst_total,Tuple.subst_total]
ipra_subst markedRestriction [subst_restrict,subst_markedWeights,Simultaneous.subst_total]

def testsAt (U V : PTm 2) (q p d f a b B L m B' L' h K x y j r t : PTm n) :=
  Fm.all (cancelsRadicals (Syn.shift q) (Syn.shift d) (var 0) ⟶
    characters U V (Syn.shift K)
      (markedRestriction (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift a)
        (Syn.shift B) (Syn.shift L) (Syn.shift m) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (markedRestriction (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (Syn.shift b)
        (Syn.shift B') (Syn.shift L') (Syn.shift h) (Syn.shift j) (Syn.shift r) (Syn.shift t) (var 0))
      (Syn.shift m) (Syn.shift h) (Syn.shift x) (Syn.shift y))

ipra_subst testsAt [Syn.shift_subst,Syn.subst_shift,subst_cancelsRadicals,
  subst_characters,subst_markedRestriction]

theorem testsAt.apply (test : Γ ⊢[PRAAx] testsAt U V q p d f a b B L m B' L' h K x y j r t)
    (cancel : Γ ⊢[PRAAx] cancelsRadicals q d W) :
    Γ ⊢[PRAAx] characters U V K (markedRestriction q p d f a B L m j r t W)
      (markedRestriction q p d f b B' L' h j r t W) m h x y := by
  ipra_elim test at W with [cancel] using [testsAt,subst_cancelsRadicals,subst_characters,
    subst_markedRestriction]

#print axioms testsAt.apply

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

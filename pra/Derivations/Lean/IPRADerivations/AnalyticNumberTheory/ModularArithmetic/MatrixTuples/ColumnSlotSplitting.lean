import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotDuality
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseSplitting

/-! # Obtaining dual transfer from a splitting on fixed columns

The two rectangular maps in the action identity can be chosen
before the away test. Only the induced test needs to be computed
afterwards. The reverse map is composed with the kernel sum,
so the splitting is required only on common fixed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth subst_signatureDepth commutingTest subst_commutingTest
  multiplicativeAction coarseTag coarseLift identityOperator kernelRetraction)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t a h c U m y l X E D R i : PTm n}

theorem slotDualRow.tested (hf : Γ ⊢[PRAAx] field q d)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one))
    (link : Γ ⊢[PRAAx] slotDualRow A q p d f j r t a h m y l E R i) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] slotDualRow A q p d f j r t a h m y l (matMul U E m m k) (matMul U R m m k) i := by
  have b := coarseTag.lift a h hf.andE₂.andE₂ (tupleDual.basis hf hi)
  have sw := matEq_symm (commutingTest.atIndex comm b.andE₁.andE₁)
  dsimp only [slotDualRow,slotLift,coarseLift] at link ⊢
  ipra_mat_mul [sw,link]

def slotLinks (A : PTm 2) (q p d f j r t a h m y l E R : PTm n) :=
  Fm.all (lt (var 0) (Tuple.total (Syn.shift q) (Syn.shift d) one) ⟶
    slotDualRow A (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift j) (Syn.shift r) (Syn.shift t) (Syn.shift a) (Syn.shift h)
      (Syn.shift m) (Syn.shift y) (Syn.shift l) (Syn.shift E) (Syn.shift R) (var 0))

ipra_subst slotLinks [Syn.shift_subst,Syn.subst_shift,Tuple.subst_total,subst_slotDualRow]

theorem slotDuality.of_split (hf : Γ ⊢[PRAAx] field q d)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (split : Γ ⊢[PRAAx] kernelRetraction A q d a h m y (l*Simultaneous.total q p d f) E D)
    (fix : let k := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq (matMul (identityOperator A q d a h c m y) R m m k) R m k)
    (low : let k := l*Simultaneous.total q p d f
      Γ ⊢[PRAAx] matEq (matMul D (matMul U R m m k) k m k) (transpose X k k) k k)
    (links : Γ ⊢[PRAAx] slotLinks A q p d f j r t a h m y l E R) :
    let k := l*Simultaneous.total q p d f
    let J := identityOperator A q d a h c m y
    Γ ⊢[PRAAx] slotDuality A q p d f j r t a h c U m y l X
      (matMul U E m m k) (matMul D J k m m) (matMul U R m m k) := by
  have src := kernelRetraction.factor c hf.andE₂.andE₂ act split
  have tgt := commutingTest.kernelImage comm fix
  dsimp only at src tgt low ⊢
  refine .andI ?_ (.andI ?_ ?_)
  · exact matEq_trans (matMul_congr_right U m m m src) (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
  · ipra_mat_mul [tgt,low]
  ipra_enter [hi] with [hf,comm] using [subst_field,subst_commutingTest,subst_signatureDepth,
    subst_ap2,subst_slotDualRow,subst_matMul,Simultaneous.subst_total]
  exact slotDualRow.tested hf comm hi (links.allOpen.wk.impE hi)

#print axioms slotDualRow.tested
#print axioms slotDuality.of_split

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

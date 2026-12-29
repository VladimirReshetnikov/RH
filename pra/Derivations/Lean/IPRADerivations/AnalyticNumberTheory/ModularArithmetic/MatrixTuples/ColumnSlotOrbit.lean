import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotAxis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseCentral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOrbitMinimum

/-! # The lifted inverse translates tested orbit matrices

Index the orbit by forward lifts. On the tested sum the product
of deep lifts can be reduced to the single lift of their product.
The marked inverse therefore acts by the same permutation as on
the regular columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest coarseLift subst_coarseLift
  basisChange coarseTag identityOperator mul_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {q d a h U m y i w : PTm n}

def forwardAction (A : PTm 2) (q d a h y w : PTm n) :=
  inst2 A (coarseLift q d a h (tupleWord q d w)) y

def slotOrbit (A : PTm 2) (q d a h c U m y w : PTm n) :=
  matMul (testedIdentity A q d a h c U m y) (forwardAction A q d a h y w) m m m

ipra_subst forwardAction [subst_inst2,subst_coarseLift,subst_tupleWord]
ipra_subst slotOrbit [subst_matMul,subst_testedIdentity,subst_forwardAction]

theorem tupleDual.product (hf : Γ ⊢[PRAAx] field q d)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) :
    Γ ⊢[PRAAx] PackedRectangle.mul q d d d (tupleDual q d i) (tupleWord q d w) ≐
      tupleWord q d (tupleMul q d (tupleInv q d i) w) := by
  have hq := hf.andE₁
  have hd := hf.andE₂.andE₁
  have inv := basisChange.frameInverse_eq hq (tupleWord_basis hq hd hi)
  exact (mul_eq q d d d inv (.eqRefl _)).eqTrans
    (tupleWord_mul_modular hq hd (tupleInv_lt hq hi) hw).eqSymm

theorem slotOrbit.move (c : PTm n) (hf : Γ ⊢[PRAAx] field q d)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) :
    Γ ⊢[PRAAx] matEq (matMul (inst2 A (slotLift q d a h i) y)
      (slotOrbit A q d a h c U m y w) m m m)
      (slotOrbit A q d a h c U m y (tupleMul q d (tupleInv q d i) w)) m m := by
  have hp := hf.andE₂.andE₂
  have b := tupleDual.basis hf hi
  have z := tupleWord_basis hf.andE₁ hf.andE₂.andE₁ hw
  have w' := tupleWord_basis hf.andE₁ hf.andE₂.andE₁
    (tupleMul_lt_modular hf.andE₁ (tupleInv_lt hf.andE₁ hi) hw)
  have prod := identityOperator.liftProduct c hp act b z w' (tupleDual.product hf hi hw)
  have s := matEq_symm (commutingTest.atIndex comm (coarseTag.lift a h hp b).andE₁.andE₁)
  have t := matEq_symm (identityOperator.commutes c hp act (coarseTag.lift a h hp z).andE₁)
  have u := identityOperator.commutes c hp act (coarseTag.lift a h hp w').andE₁
  dsimp only [slotOrbit,testedIdentity,forwardAction,slotLift,coarseLift] at prod u ⊢
  ipra_mat_mul [s,t,prod,u]

#print axioms tupleDual.product
#print axioms slotOrbit.move

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

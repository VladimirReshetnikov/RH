import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRestrictedSlotTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalUniformReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExtensionProduct

/-! # The exact trace for powers on a regular span

The regular frame supplies the intertwining of the basis and
the reader identity. The second power has positive exponent.
The first is allowed to have exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1430000
set_option maxRecDepth 28800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest)
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalCyclicAction (power)
open RationalInvariantSubspace (extension extension_powers eval_action)
open RationalProjectedEnergy (intertwines_at)
open RationalProjectedEnergy.Regular (Span)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} (b : Span n)
  {j r t a h c U m y S R : PTm n}

theorem slotRestriction.basis (hq : Γ ⊢[PRAAx] le two b.q) (hp : Γ ⊢[PRAAx] le two b.p)
    (hj : Γ ⊢[PRAAx] lt j b.f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total b.q b.d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total b.q b.d one) (monus b.f (succ j))*Tuple.total b.p b.d b.f)) :
    let Q := slotRestriction b.q b.p b.d b.f j r t b.m b.target b.basis b.reader zero
    Γ ⊢[PRAAx] matEq (matMul b.basis Q b.rows b.target b.target)
      (matMul (fixedAction b.q b.p b.d b.f j r t b.m zero) b.basis b.rows b.rows b.target)
      b.rows b.target := by
  have h := fixedIndex_lt hq hp hj hr ht (Tuple.total_pos b.d one hq)
  have e := intertwines_at (b.basis_intertwines hq hp) h
  unfold Span.actions Span.actionCode at e
  ipra_rw [eval_action] at e using [subst_matEq,subst_matMul]
  exact e

theorem restrictedSlotLinks.spanPowers (X Y u w : PTm n)
    (hf : Γ ⊢[PRAAx] field b.q b.d) (hp : Γ ⊢[PRAAx] le two b.p)
    (hj : Γ ⊢[PRAAx] lt j b.f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw b.q (signatureDepth a b.d h)) b.d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw b.q (signatureDepth a b.d h)) b.d m y U)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total b.q b.d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total b.q b.d one) (monus b.f (succ j))*Tuple.total b.p b.d b.f))
    (src : Γ ⊢[PRAAx] matEq (testedIdentity A b.q b.d a h c U m y) (matMul S R m b.target m) m m)
    (low : Γ ⊢[PRAAx] matEq (matMul R S b.target m b.target)
      (transpose (matMul (slotRestriction b.q b.p b.d b.f j r t b.m b.target b.basis b.reader zero)
        (matMul (power X b.target u) (power Y b.target (succ w)) b.target b.target b.target)
        b.target b.target b.target) b.target b.target) b.target b.target)
    (links : Γ ⊢[PRAAx] restrictedSlotLinks A b.q b.p b.d b.f j a h m y b.m b.target b.basis b.reader S) :
    Γ ⊢[PRAAx] exactSlotTrace A b.q b.p b.d b.f j r t a h c U m y b.m
      (matMul (power (extension b.basis b.reader X b.rows b.target) b.rows u)
        (power (extension b.basis b.reader Y b.rows b.target) b.rows (succ w)) b.rows b.rows b.rows) :=
  restrictedSlotLinks.exactTrace hf hp hj act comm hr ht
    (slotRestriction.basis b hf.andE₁ hp hj hr ht) (extension_powers X Y u w b.reader_left) src low links

#print axioms slotRestriction.basis
#print axioms restrictedSlotLinks.spanPowers

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

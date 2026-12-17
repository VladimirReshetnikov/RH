import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyDivisor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphClearing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCyclicOrbitTests

/-! # One global clearing matrix for the selected translates

All local tests use the same pool, measured in the same coordinates.
The determinant of its graph clearing matrix divides the effective
product raised to the greedy step count. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open RationalLocalClearing (allBudgets covers greedy_divisor)
open RationalGraphColumns (divisor)
open RationalMatrixAlgebra (matMul)
open RationalGreedySubspaceSelection (greedyRank greedyBasis greedy199Param translateBlockBody)
open RationalSymmetricFactorization (symmetric positivePivots)
open EffectiveIndexPayment (errorUnit)
open EffectiveIndexSupport (subst_scanProduct)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCofinalNearScale (atNear)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open TerminalJoinComparison (lossWeight lossScale)
open TerminalJoinNearBound (baseLogNum baseLogDen charge loss translateCount placeCount)
open SpreadRamifiedOrbit (selectionResult)
open RationalCyclicAction (retained)
open RootFreeGreedyRank (greedyStepCount199)

section Uniform

variable {n : ℕ} {Γ : List (Fm PTm n)} (I : Index n) (f s : PTm n)

def Index.shift (I : Index n) : Index (n+1) :=
  ⟨Syn.shift I.level, Syn.shift I.cutoff, Syn.shift I.disc, Syn.shift I.modulus,
    Syn.shift I.steps, Syn.shift I.a, Syn.shift I.b⟩

def price := allowance I.shift (var 0) (Syn.shift f) (Syn.shift s)

theorem shift_multiplier : Syn.shift (multiplier I f s) =
    multiplier I.shift (Syn.shift f) (Syn.shift s) := by
  simp only [Syn.shift,multiplier,Index.shift,SourceIndexEffectiveProduct.effectiveProduct,
    SourceIndexProduct.indexProduct,SourceIndexProduct.levelExponent,
    SourceIndexEffectiveProduct.numerator,subst_scanProduct,QuarticTaylorBudgets.subst_strictBinaryLength,
    PTm.subst_mul,PTm.subst_add,PTm.subst_succ,subst_ap2,two,PTm.subst_zero]

theorem covered (level : Γ ⊢[PRAAx] le one I.level) :
    Γ ⊢[PRAAx] covers (price I f s) (multiplier I f s) := by
  unfold covers
  rw [shift_multiplier]
  exact .allI (.impI (allowance_le I.shift _ _ (Order.shift_one_le level).wk Prf.hyp0))

theorem cleared_selection (U : PTm 2) (R G L N m k x j : PTm n)
    (level : Γ ⊢[PRAAx] le one I.level)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] allBudgets U R L N m k x (price I f s)) :
    let B := greedyBasis U G N m k x j
    let r := greedyRank U G N m k x j
    let d := divisor (matMul R B L m r) L r
    Γ ⊢[PRAAx] dvd d (pw (multiplier I f s) j) ⋏ le d (pw (multiplier I f s) j) :=
  greedy_divisor U R G L N m k x _ _ j sym piv hN (positive I f s level) (covered I f s level) tests

end Uniform

variable {Γ : List (Fm PTm 1)} (S : Inputs) (n t M : PTm 1)

def unit := errorUnit (lossWeight (atNear S n t) (totalPlaceCount n) n)
  (baseLogNum S n t M) (baseLogDen S n t M)
  (lossScale (atNear S n t) (placeCount S n t) (totalPlaceCount n) n)

/-- Use the actual count and dimension of the selected pool. The first
power bound retains the full index charge used by the height budget.
The second applies the translate count at the terminal loss. -/
theorem selection_charge (I : Index 1) (U : PTm 2)
    (G H E F T N m s v y f ℓ J R L α Y k Dc Zn : PTm 1)
    (level : Γ ⊢[PRAAx] le one I.level)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N)
    (rateBound : Γ ⊢[PRAAx] le (rate I f * Dc) (Zn * unit S n t M))
    (sel : Γ ⊢[PRAAx] selectionResult S n t M U G H E F T N m s v y f ℓ J R L
      α (allowance I ℓ f s) Y k)
    (tests : Γ ⊢[PRAAx] allBudgets (translateBlockBody U) R L N m k
      (greedy199Param G zero Y m k y) (price I f s)) :
    let x := greedy199Param G zero Y m k y
    let j := greedyStepCount199 v (retained H T s f) (baseLogNum S n t M) (baseLogDen S n t M)
    let B := greedyBasis (translateBlockBody U) G N m k x j
    let r := greedyRank (translateBlockBody U) G N m k x j
    let d := divisor (matMul R B L m r) L r
    Γ ⊢[PRAAx] dvd d (pw (multiplier I f s) j) ⋏
      le (pw d Dc) (pw two (Zn * charge S n t M j s)) ⋏
      le (pw d Dc) (pw two (Zn * (num 3*v*loss S n t M))) := by
  intro x j B r d
  have div := cleared_selection I f s _ _ _ _ _ _ _ _ j level sym piv hN tests
  have cost := pw_le_pw Dc div.andE₂
  have count : Γ ⊢[PRAAx] translateCount S n t M j s v := sel.andE₂.andE₁
  exact .andI div.andE₁ (.andI
    (le_trans cost (multiplier_bound I f s j _ _ _ _ Dc Zn rateBound))
    (le_trans cost (paid I f s j v _ _ _ _ Dc Zn count rateBound)))

#print axioms covered
#print axioms cleared_selection
#print axioms selection_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

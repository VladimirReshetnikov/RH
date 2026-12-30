import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexLocalTests

/-! # Zero clearing cost in the projected source

A level map of cost zero and an augmentation of precision zero
give a restriction of cost zero at every prime, even when the
prescribed allowance is positive. Transfer this cost to the
translated blocks before selecting their columns. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 45600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra

open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalBlockProjection (rotation_laws)
open RationalCyclicAction (cost_after_power pricedRestriction subst_pricedRestriction
  priced_identity priced_clear priced_minor)
open RationalFullRankSolver (tested)
open RationalGreedySubspaceSelection (greedy199Param subst_greedy199Param translateBlockBody)
open RationalLocalClearing (allBudgets localBudget localBudget_test subst_localBudget)
open RationalLocalModuleLength (modLen)
open RationalMatrixAlgebra (condVal_one condVal_zero)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalReferenceGram (count)
open TerminalSourceFamilyTable (columns)
open SpreadColumnBasis (sumWidth degreeRoom scalar_gauges repeated_inputs tested_classes
  subst_sumWidth subst_degreeRoom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem priced_restriction_zero (I : Index n) (L : LevelMap n) (A : Augmentation n)
    {p H V F T m s d f : PTm n} (free : L.cost = zero) (prec : A.precision = zero)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] checks I L A p H V F T m s d f) :
    Γ ⊢[PRAAx] pricedRestriction p (restriction I L A p s) s zero := by
  unfold restriction
  unfold checks at h
  ipra_cases (eq_or_ne p I.level) as [level,off] with [hp,h]
  · have test := (h.andE₁.impE level).andE₁
    unfold levelChecks at test
    ipra_rcases test as ⟨_,_,_,change,up⟩
    have cost := cost_after_power (i := L.iter) hp change up
    rw [free] at cost
    ipra_rw [condVal_one (eqb_of_eq level)] using [subst_pricedRestriction]
    exact priced_clear hp (le_congr (.eqRefl _) (mul_zero _) cost)
  have test := h.andE₂.impE off
  ipra_rw [condVal_zero (eqb_of_ne off)] using [subst_pricedRestriction]
  ipra_cases (eq_or_ne (marked I p) one) as [yes,no] with [hp,test]
  · ipra_rw [condVal_one (eqb_of_eq yes)] using [subst_pricedRestriction]
    apply priced_minor hp (test.andE₁.impE yes).andE₁
    rw [prec]
    unfold modLen
    exact le_congr (.eqRefl _) (mul_zero _) (Common.monus_le_self _ _)
  ipra_rw [condVal_zero (eqb_of_ne no)] using [subst_pricedRestriction]
  exact priced_identity _ _ hp

variable {I : Index n} {U : PTm 2} {p S q c Y X k f J z B R L m N y P Z s A W H : PTm n}

theorem local_budget_zero (G : PTm n) {a : PrimeData n}
    (free : a.level.cost = zero) (prec : a.aug.precision = zero)
    (hp : Γ ⊢[PRAAx] prime p)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c k f J A W H)
    (h : Γ ⊢[PRAAx] localTests I U p S q c Y X k f J z B R L m N y P Z s a) :
    Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (pool S q c Y X k f z B P Z m s) m s y) zero := by
  dsimp only [localTests] at h
  ipra_rcases h as ⟨inputs,read,proj,scale,lift⟩
  have src := scalar_gauges hp room.andE₁ room.andE₂.andE₁ dim (.eqRefl _) inputs
  have laws := rotation_laws z f B (count (cellDiagram S q c) (columns S)) dim
  have data := index_restriction I a.level a.aug hp lift
  have price := priced_restriction_zero I a.level a.aug free prec hp lift
  have cost := a.target.measured_budget (G := G) hp read src.andE₁ src.andE₂ laws.andE₁
    laws.andE₂.andE₁ proj scale price data.andE₂
  have family := tested_classes hp dim room (repeated_inputs (pw_one_le (Common.one_le_succ z) f) inputs)
  unfold tested at family
  exact localBudget_test hp src.andE₁ family.andE₂.andE₂.andE₂ cost.andE₂

theorem all_budgets_zero (G : PTm n) {a : PrimeData (n+1)}
    (free : a.level.cost = zero) (prec : a.aug.precision = zero)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (room : Γ ⊢[PRAAx] degreeRoom S q c k f J A W H)
    (h : Γ ⊢[PRAAx] everyPrime I U S q c Y X k f J z B R L m N y P Z s a) :
    Γ ⊢[PRAAx] allBudgets (translateBlockBody U) R L N m s
      (greedy199Param G zero (pool S q c Y X k f z B P Z m s) m s y) zero := by
  unfold allBudgets
  ipra_enter [hp] with [dim,room] using [subst_localBudget,subst_greedy199Param,subst_pool,
    subst_sumWidth,subst_degreeRoom]
  exact local_budget_zero _ free prec hp dim room (h.allOpen.wk.impE hp)

#print axioms priced_restriction_zero
#print axioms local_budget_zero
#print axioms all_budgets_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

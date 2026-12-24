import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.DampedMaskRow
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.ReciprocalTable
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicSieveCell

/-! # Matrix entries given by subsets of one reciprocal table

The index l names a position in the table. P i j l records whether
that position contributes to cell (i,j). Each cell has a list program
F i j, so P itself may be described by a mathematical predicate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open BinaryDamping (weights weights_at damped_bounds)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalFiniteSum (sum)
open RationalMask (pick removed removed_at)

def maskedCells (M : PRAModel) (x : M.V) (S r N m V : PTm 1) (u : PTm 2)
    (F : PTm 1 → PTm 1 → PTm 2) (P : PTm 1 → PTm 1 → PTm 1 → Prop) : Prop :=
  let y := (var 0 : PTm 1)
  ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    rationalEq (cell S i j) (sum (F i j) N y) ∈ theory M x ∧
    ∀ l, lt l N ∈ theory M x →
      pick M x (P i j l) (inst2 (F i j) l y) (inst2 (weights m V u) l y)

variable {M : PRAModel} {x : M.V} {S T r N m V : PTm 1} {u : PTm 2}
  {F G : PTm 1 → PTm 1 → PTm 2} {P Q : PTm 1 → PTm 1 → PTm 1 → Prop}

theorem maskedCells.lists (h : maskedCells M x S r N m V u F P)
    (size : ∀ l, lt l N ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x) :
    cellLists M x S r N (weights m V u) F := by
  intro i j hi hj
  obtain ⟨read,data⟩ := h i j hi hj
  refine ⟨read,fun l hl => (data l hl).interval ?_⟩
  rw [weights_at]
  exact ipra_fact [hu := size l hl] => (damped_bounds m (pw two V) hu).andE₁

theorem maskedCells.removal (h : maskedCells M x S r N m V u F P)
    (g : maskedCells M x T r N m V u G Q)
    {i j l : PTm 1} (hi : lt i r ∈ theory M x) (hj : lt j r ∈ theory M x)
    (hl : lt l N ∈ theory M x) (sub : Q i j l → P i j l) :
    pick M x (P i j l ∧ ¬ Q i j l) (inst2 (removed (F i j) (G i j)) l (var 0))
      (BinaryDamping.damped m (pw two V) (inst2 u l (var 0))) := by
  rw [removed_at,← weights_at]
  exact ((h i j hi hj).2 l hl).diff ((g i j hi hj).2 l hl) sub

#print axioms maskedCells.lists
#print axioms maskedCells.removal

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

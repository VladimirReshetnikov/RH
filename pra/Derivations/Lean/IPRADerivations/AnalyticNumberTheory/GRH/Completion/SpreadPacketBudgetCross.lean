import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetInstances
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRawEntries

/-! Cancel the full source square in the weighted correlation budget. At one translate the comparison on each unnormalized cross entry is accuracy to the fourth power times its profile divided by the retained dimension and profile denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadGramError (unitFraction sub_congr)
open SpreadPacketProjection (allowance rawCost small rectangle weighted_cost)
open SpreadTranslatedTable (translate)
open SpreadPositiveType (crossGram)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Ω : Set (Fm PTm n)}

def crossEntry (S : PTm 3) (M d y g i j : PTm n) :=
  cell (crossGram (translate S M d zero y) (translate S M d g y) M d) i j

theorem cross_allowance (j d b w : PTm n)
    (hj : Γ ⊢[PRAAx] le one j) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] rawCost (accuracy b*accuracy b) (allowance j w) ≐
      allowance (j*(d*d)) (w*unitCost d b) := by
  unfold rawCost allowance unitFraction naturalPoint unitCost
  ipra_gauss_eq with [hj,hd]

theorem cross_excess (S : PTm 3) (f : PTm 2) (M d y x T b v g : PTm n)
    (max : Maximal Consistent Ω) (hd : le one d ∈ Ω) (ht : le one (T*v) ∈ Ω)
    (h : ∀ i j : PTm n, lt i d ∈ Ω → lt j d ∈ Ω →
      small (rawCost (accuracy b*accuracy b) (allowance (T*v) (inst2 f g x)))
        (crossEntry S M d y g i j) ∈ Ω) :
    positive (excess S f M d y x T b v g) ∈ Ω := by
  refine weighted_cost (crossGram (translate S M d zero y) (translate S M d g y) M d)
    d d (T*v) (inst2 f g x*unitCost d b) max ?_
  intro i j hi hj
  let a := rawCost (accuracy b*accuracy b) (allowance (T*v) (inst2 f g x))
  let Δ := [le one d,le one (T*v),small a (crossEntry S M d y g i j)]
  have get (n : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get n := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,a,hd,ht,h i j hi hj])
    (positive_congr (sub_congr (cross_allowance _ _ _ _ (get 1) (get 0)) (.eqRefl _)) (get 2))

#print axioms cross_allowance
#print axioms cross_excess

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

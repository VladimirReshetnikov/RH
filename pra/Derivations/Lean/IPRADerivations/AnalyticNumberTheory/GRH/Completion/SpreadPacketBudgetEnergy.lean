import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetUnit

/-! Sum the actual Gram errors in the singleton test at unit scale. Young's inequality then gives a sharp fourth moment for the original packet. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadGramError (deviation deviation_at)
open SpreadPacketProjection (charge rectangle_cost small rawCost allowance)
open SpreadProjectedOrbit (sixth)
open SpreadLinkYoung (estimate)
open SpreadTranslatedTable (translate)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixCompression (energy)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

def rawSquare (b d : PTm n) := rawCost (accuracy b*accuracy b)
  (allowance ((sixth b*sixth b)*((one+zero)*(d*d))) (one*d))

def unitTest (S : PTm 3) (M d y b : PTm n) :=
  let C := gram (translate S M d zero y) M d
  positive (qsub (naturalPoint d) (energy (deviation C d (accuracy b*accuracy b) one) d d))

theorem unit_test (S : PTm 3) (M d y b : PTm n)
    (max : Maximal Consistent Ω) (hb : le (num 9) b ∈ Ω) (hd : le one d ∈ Ω)
    (test : ∀ i j : PTm n, lt i d ∈ Ω → lt j d ∈ Ω →
      small (rawSquare b d) (error S M d y (accuracy b*accuracy b) i j) ∈ Ω) :
    unitTest S M d y b ∈ Ω := by
  let C := gram (translate S M d zero y) M d
  let k := accuracy b*accuracy b
  let X := deviation C d k one
  have pay := close max (Γ := [le (num 9) b,le one d]) (by simp [Uses,hb,hd])
    (unit_payment b d Prf.hyp0 Prf.hyp1)
  refine charge max pay (rectangle_cost X d d (tolerance b d) max ?_)
  intro i j hi hj
  let Δ := [le (num 9) b,le one d,lt i d,lt j d,small (rawSquare b d) (error S M d y k i j)]
  have get (z : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get z := .hyp (List.get_mem _ _)
  have a : Δ ⊢[PRAAx] le one b := le_trans (by ipra_pos) (get 0)
  exact close max (Γ := Δ) (by simp [Δ,Uses,k,hb,hd,hi,hj,test i j hi hj])
    (replace_bound (tolerance_eq b d a (get 1)).eqSymm
      ((deviation_at C d k one i j (get 2) (get 3)).eqTrans (unnormalized _ _ _)) (get 4))

def cap (b : PTm n) := (accuracy b*accuracy b+one)*(accuracy b*accuracy b+one)

theorem fourth_moment {Γ : List (Fm PTm n)} (S : PTm 3) (M d y b : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (e : Γ ⊢[PRAAx] unitTest S M d y b) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (cap b*d)) (SpreadPositiveType.weight S M d zero y)) :=
  estimate (gram (translate S M d zero y) M d) d (accuracy b*accuracy b) one hd (le_refl one) e

#print axioms unit_test
#print axioms fourth_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

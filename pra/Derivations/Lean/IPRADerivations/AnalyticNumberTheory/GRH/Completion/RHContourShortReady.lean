import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortCosts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinShort
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourLaplaceSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourEnvelope

/-! Budget the contour and the right-hand samples on one short grid.
Use the same Taylor accuracy for both. The sample budget includes a
factor of four for splitting the error after increasing the seed
precision by one bit. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortReady

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourEnvelope (size)
open RHContourLaplaceSeed (denominator)
open RHContourMellinGrid (ready)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourShortCosts (weight accuracy multiplier total degree_paid)
open RHContourShortCutoff (bits)
open RHContourShortGrid (grid cutoff clock_paid)
open RHContourTaylorPayment (scale)
open RHContourTubeContinuation (T)
open RHContourWindow (Window)
open RHContourWindowWeight (cost)
open SignedGammaWindowSelection.Grid (scalarAt)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowCost (J H f : PTm n) := num 11+num 40*cost J H f (chartOrigin J)

ipra_subst rowCost

theorem rows (N b W C J H f l p : PTm n)
    (hN : Γ ⊢[PRAAx] le N (unit l*b)) (hw : Γ ⊢[PRAAx] le W (weight C l)) :
    let m := accuracy C (rowCost J H f) l p
    Γ ⊢[PRAAx] le (N*(W*num 11)) (b*unit m) ⋏
      le (N*(W*num 5)*(num 4*denominator J H f (succ p))) (b*unit m) := by
  intro m
  have hc : Γ ⊢[PRAAx] le (num 11) (rowCost J H f*unit (succ p)) := by
    ipra_le! with [unit_positive (Γ := Γ) (succ p)] using [rowCost]
  have hs : Γ ⊢[PRAAx] le (num 5*(num 4*denominator J H f (succ p)))
      (rowCost J H f*unit (succ p)) := by
    unfold denominator
    ipra_rw [ModelGermPole.unit_succ (succ p)]
    ipra_le! using [rowCost]
  exact .andI (total _ _ _ _ _ _ _ _ hN hw hc)
    (le_congr (by ipra_ring) (.eqRefl _) (total _ _ _ _ _ _ _ _ hN hw hs))

def floor (w : Window n) (q a C : PTm n) :=
  RHContourTaylorPayment.floor (size w.J w.H) (multiplier q a C (rowCost w.J w.H w.f)) (T w)

def digits (w : Window n) (B C l : PTm n) :=
  accuracy C (rowCost w.J w.H w.f) l (seedPrecision w B)

/-- The two scalar programs for the grid and the extra clock are chosen
before the point programs. The conclusion holds at any substitution. -/
theorem paid (qF dF bF rF extraF : PTm 1) (x : PTm n) (w : Window n) (B C a W : PTm n) :
    let g := grid qF dF bF rF extraF
    let q := scalarAt qF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let l := bits q b r
    let N := panels g (cutoff q b r) x
    let m := digits w B C l
    let M := size w.J w.H
    (Γ ⊢[PRAAx] le (floor w q a C) B) →
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] le (binaryLength b+r) (a*scale w B)) →
    (Γ ⊢[PRAAx] le (RHContourMellinPayment.cost M l m) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le W (weight C l)) →
    (Γ ⊢[PRAAx] ready g N x (degree w B) M l m ⋏ le m (scalarAt g.logClock x) ⋏
      le (N*(W*num 11)) (nodeDen g x*unit m) ⋏
      le (N*(W*num 5)*(num 4*denominator w.J w.H w.f (succ (seedPrecision w B)))) (nodeDen g x*unit m)) := by
  intro g q b r l N m M hc hb ha he hw
  have deg := degree_paid w B M q a b r C (rowCost w.J w.H w.f) hc hb ha
  have gridReady := RHContourMellinShort.ready_at qF dF bF rF extraF x M (degree w B) m he deg
  have nodes : Γ ⊢[PRAAx] le N (unit l*nodeDen g x) :=
    le_trans (le_trans (le_add_left _ _) (le_add_left _ _)) gridReady.andE₁
  have read := (RHContourShortGrid.read (Γ := Γ) qF dF bF rF extraF x).andE₂.andE₂.andE₁
  have more := clock_paid (Γ := Γ) q (scalarAt dF x) b r (scalarAt extraF x)
  have later : Γ ⊢[PRAAx] le m (scalarAt g.logClock x) :=
    le_trans (le_trans (le_add_left _ _) he)
      (le_congr (.eqRefl _) read.eqSymm (le_trans (le_add_left _ _) more))
  exact .andI gridReady (.andI later
    (rows N _ W C w.J w.H w.f l (seedPrecision w B) nodes hw))

#print axioms rows
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShortReady

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUniformGuard
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualBudgetGradedSelectors

/-! Apply one finite expansion to all live outputs at the existing adaptive lift precision. -/

set_option autoImplicit false
set_option maxHeartbeats 2870000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum degreeCounts)
open TerminalFillingKronecker (totalDegree)
open TerminalJetExponential (scales)
open TerminalJetDivisibility (coefficient)
open GaussianRationalHorner (qzero)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open ReplayLinear (network tariffsAt)
open SiteRead (unitInput)
open LiftDual (dualMatrix gradedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- One source series suffices for every live label and coordinate. -/
def sourceRows (Ω : Set (Fm PTm 1)) (P b S Y r J D : PTm 1) (G : PTm 2) : Prop :=
  let d := traceHeightSum Y r r
  let U := volume a.Q b a.m
  let R := network a P (tariffsAt a b) b (unitInput a b)
  let B := dualMatrix a P R U b d
  ∃ s : SourceTerms, s.admissible a b d ∈ Ω ∧ s.represents a b D d J G ∈ Ω ∧
    ∀ i : PTm 1, lt i (slotTerms b S Y r) ∈ Ω →
      (coefficient (slotFilling b S Y r) r d i ≐ qzero) ∉ Ω →
      (totalDegree (degreeCounts (succ d) i (slotCount a.Q b)) (slotCount a.Q b) ≐ d) ∈ Ω →
      ∀ l : PTm 1, lt l a.degree ∈ Ω → s.matchesColumn a P b d J i l B ∈ Ω

theorem graded_of_source (H b S Y r J D I C : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (hb : le b a.N ∈ theory M x) (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (wide : lt (pw (succ (traceHeightSum Y r r)) (volume a.Q b a.m) * traceHeightSum Y r r *
      slotCount a.Q b) J ∈ theory M x) :
    let d := traceHeightSum Y r r
    let F := jetFunctional d (volume a.Q b a.m) G
    let P := H + VectorGrid.depth (succ H + guardDigits a.p F J) J zero
    sourceRows a (theory M x) (succ P) b S Y r J D G →
      gradedRows a (theory M x) (succ P) b S Y r J D I G := by
  intro d F P rows i hi live deg l hl
  obtain ⟨s,ok,src,read⟩ := rows
  have col := read i hi live deg l hl
  have nil : Uses (theory M x) [] := by simp [Uses]
  have u := prepend ok (prepend src (prepend col (prepend wide nil)))
  have v := prepend hb (prepend perm (prepend lim u))
  have z := prepend hp (prepend hl (prepend deg (prepend hI (prepend hs v))))
  apply close (maximal M x) z
  have room := common_order_degree a.p d (volume a.Q b a.m) (slotCount a.Q b) i J H P F
    (item z 0) (item z 2) (item z 11) (le_refl _)
  have high := le_trans (le_trans (le_add_left _ _) room)
    (le_trans (le_succ_self _) (le_succ_self _))
  exact source_terms_integral a s (succ P) b D I C d J l i G _
    (item z 0) (item z 1) (item z 2) high (item z 3) (item z 4)
    (item z 5) (item z 6) (item z 7) (item z 8) (item z 9) (item z 10)

#print axioms graded_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

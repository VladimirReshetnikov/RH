import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnCost

/-! # Instantiate the selector using the recorded columns

The counts in the prime calculation are exact counts of the
specified selectors. This gives both the pointwise upper guard
on the histogram and the required degree in the other direction. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (selectorCeiling)
open Totient (phi)
open Primes (prime)
open ExponentialScales (scales)
open ReducedResidues (forwardTable inverseTable partner_permutations)
open MinorSource (records)
open SiteRead (fullRecords fullLabels exactCounts tableBounds full_stage_degree stage_counts_code)
open GradeBudget (enough subst_enough histogram enough_refl)

variable {k : ℕ} {Γ : List (Fm PTm k)} (a : PrimeStage k)

def network (S t V b : PTm k) : FamilyNetwork k :=
  let E := a.branch.gaps a.t
  let r := a.branch.count a.t
  { records := fullRecords V t (phi a.D) b
    p := a.p
    J := a.branch.depth a.t
    S := S
    m := t
    N := a.rank
    r := r
    Q := phi a.D
    marks := a.marks
    counts := a.counts
    forward := forwardTable a.p a.D E r
    inverse := inverseTable a.p a.D E r
    edges := E }

def traceDegree (t V b G Z : PTm k) :=
  let Q := phi a.D
  let R := fullRecords V t Q b
  MinorSource.degree (records R (fullLabels t Q) V G Z t Q b) R Q

def priced (S t V b G Z w : PTm k) :=
  let A := a.network S t V b
  let d := a.traceDegree t V b G Z
  let cost := slotCost a.p A.Q b d
  let den := a.branch.denominator a.p
  let I := a.branch.rate a.p
  let C := a.branch.scale a.p
  prime a.p ⋏ A.permutation ⋏ A.limited ⋏ le I den ⋏ scales a.p den I C ⋏
    enough (histogram A V) A.counts A.Q A.N ⋏
    zle (a.lower cost w) (selectorCeiling a.p A.J den I C d cost w A.fees)

theorem price_at_records (S t V b G Z w : PTm k)
    (ok : Γ ⊢[PRAAx] a.valid) (hb : Γ ⊢[PRAAx] le b a.rank)
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) b)
    (rows : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    Γ ⊢[PRAAx] a.priced S t V b G Z w := by
  have parts := ok
  unfold valid at parts
  ipra_rcases parts as ⟨hp,nd,hD,_,_,_,_,hm,hh,room,_⟩
  let Q := phi a.D
  let X := residueOrders a.D a.q a.x a.b
  let W := residueWeights a.D a.places a.x a.N a.b
  have degree := full_stage_degree X W a.m a.h a.j a.g V G Z t Q b hm hh room hb columns rows
  have code := stage_counts_code X W a.m a.h a.j a.g V t Q b rows
  have laws := a.branch.scale_laws a.p hp
  refine .andI hp (.andI (partner_permutations a.p a.D _ _ hD hp nd)
    (.andI (a.branch.limited a.t) (.andI laws.andE₁ (.andI laws.andE₂ (.andI ?_ ?_)))))
  · change Γ ⊢[PRAAx] enough (MinorBudget.counts (fullRecords V t Q b) V Q a.rank) a.counts Q a.rank
    ipra_rw [code] using [subst_enough]
    exact enough_refl _ _ _
  exact a.selector _ _ _ ok (le_congr (.eqRefl _) degree.eqSymm (le_refl _))

#print axioms price_at_records

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

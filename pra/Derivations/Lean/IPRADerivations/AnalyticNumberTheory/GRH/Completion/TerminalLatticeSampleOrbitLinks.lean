import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitProjected

/-! Evaluate the fixer and link tests on the original packet table. The compression and both dimension fields come from the sample layout, and the source guards supply the numerical lower bound for the base. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadInducedAction (coisometry)
open SpreadGreedyStack (fields)
open SpreadRamifiedBudget (accuracy)
open SpreadProjectedOrbit (Links price)
open TerminalContext (Consistent Uses close and_mem)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank_bound)
open SpreadColumnBasis (rank_of_coisometry)
open SpreadTranslatedUnitary (action)
open SpreadLinkYoung (deviation_test)
open SpreadProjectedOrbit (discarded)

def ambientPacket := packetProgram p.P frontReader

def linkTests (s₀ : Links 1) (perm inv U : PTm 2) :=
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  let G := succ p.j₀
  le one p.a.columns ⋏ le one p.c ⋏ le p.f b ⋏ le (pw b (num 9)) (succ p.z) ⋏
    shape p.Q p.a.columns p.R ⋏ coisometry p.Q p.a.columns p.R ⋏
    action p.ambientPacket perm inv U G p.R p.d p.inner ⋏
    deviation_test p.ambientPacket p.R p.d p.inner b ⋏
    discarded p.ambientPacket p.Q G p.a.columns p.R p.d p.inner SpreadLevelScale.discarded ⋏
    price s₀ p.ambientPacket perm G p.R p.d p.inner b p.a.columns

theorem projection_of_links (s₀ : Links 1) (perm inv U : PTm 2)
    (hb : Γ ⊢[PRAAx] le (num 9) (TerminalJoinNearBound.base s cutoffCoordinate t))
    (e : Γ ⊢[PRAAx] p.linkTests s₀ perm inv U) :
    Γ ⊢[PRAAx] p.projectionTests (accuracyAt (s := s) (t := t)) := by
  unfold linkTests at e
  ipra_rcases e as ⟨hv,hc,hf,level,sq,iso,act,dev,drop,links⟩
  have hm := le_trans hv (le_congr (rank_of_coisometry p.Q p.a.columns p.R sq iso)
    (.eqRefl _) (rank_bound _ _ _))
  have hd := Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ p.z) p.f)
  have outside := fields (Γ := Γ) p.j₀ p.d p.a.columns p.m p.request
  have inside := fields (Γ := Γ) p.j₀ p.d p.R p.m (pairT p.key p.payload)
  have lay := packed_layout (Γ := Γ) p.j₀ p.d p.a.columns p.R p.m p.Q p.key p.payload
  have pr := SpreadInducedAction.projected backReader frontReader p.ambientPacket p.Q
    (succ p.j₀) p.a.columns p.R p.d p.y p.inner lay
  have hG : Γ ⊢[PRAAx] succ (fstT p.y) ≐ succ p.j₀ := congrSucc outside.andE₁
  have obs := SpreadProjectedOrbit.estimates s₀ p.T p.ambientPacket perm inv U p.Q
    (succ p.j₀) p.a.columns p.R p.d p.y p.inner (TerminalJoinNearBound.base s cutoffCoordinate t)
    iso pr hG (congrSucc inside.andE₁) outside.andE₂.andE₂.andE₁ inside.andE₂.andE₂.andE₁
    outside.andE₂.andE₁ inside.andE₂.andE₁ act hm hd hv hb dev drop links
  let A := accuracyAt (s := s) (t := t)
  have result : Γ ⊢[PRAAx] SpreadProjectedOrbit.near p.T (succ (fstT p.y)) p.a.columns p.d p.y A A ⋏
      SpreadAggregateOrbit.raw p.T (succ (fstT p.y)) p.a.columns p.d p.y A A := by
    ipra_rw [hG] using [SpreadProjectedOrbit.subst_near,SpreadAggregateOrbit.subst_raw]
    exact obs.andE₂
  exact .andI hv (.andI hc (.andI hf (.andI level (.andI obs.andE₁ result))))

theorem orbit_of_links (s₀ : Links 1) (perm inv U : PTm 2)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (e : Γ ⊢[PRAAx] p.linkTests s₀ perm inv U) :
    Γ ⊢[PRAAx] p.projectedOrbit (accuracyAt (s := s) (t := t)) :=
  p.orbit_of_projection _ srcF srcG large
    (p.projection_of_links s₀ perm inv U (nine srcF srcG large) e)

#print axioms projection_of_links
#print axioms orbit_of_links

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

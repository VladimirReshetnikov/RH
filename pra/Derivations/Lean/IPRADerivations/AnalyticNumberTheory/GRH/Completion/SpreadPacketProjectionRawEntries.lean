import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionRawError

/-! Use the raw amplitude difference at each group and source-pair address. This yields the required moment for the computed discrepancy table without an auxiliary matrix identity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint)
open SpreadPairingFlat (slot)
open SpreadProjectedOrbit (sixth remainders errors_at)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

def rawDifference (A U : PTm 2) (d b a z g i : PTm n) :=
  qsub (qmul (naturalPoint b) (slot (inst2 U g z) d i)) (slot (inst2 A g a) d i)

theorem raw_entries (A U : PTm 2) (K d b a z u : PTm n)
    (max : Maximal Consistent Ω) (hb : le one b ∈ Ω)
    (h : ∀ g i : PTm n, lt g K ∈ Ω → lt i (d*d) ∈ Ω →
      small (rawCost b u) (rawDifference A U d b a z g i) ∈ Ω) :
    rectangle (remainders A U K d b b a z) K (d*d) u Ω := by
  intro g i hg hi
  let Δ := [le one b,lt g K,lt i (d*d),small (rawCost b u) (rawDifference A U d b a z g i)]
  have get (j : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get j := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,hb,hg,hi,h g i hg hi])
    (raw_error b u _ _ _ (get 0) (errors_at A U K d b b a z g i (get 1) (get 2)) (get 3))

theorem raw_moment (A U : PTm 2) (J H d b k a z : PTm n)
    (max : Maximal Consistent Ω) (hk : le one k ∈ Ω)
    (h : ∀ g i : PTm n, lt g (J+H) ∈ Ω → lt i (d*d) ∈ Ω →
      small (rawCost k (allowance ((sixth b*sixth b)*((J+H)*(d*d))) (J*d)))
        (rawDifference A U d k a z g i) ∈ Ω) :
    momentEntries (remainders A U (J+H) d k k a z) J H d b Ω :=
  raw_entries A U _ _ _ _ _ _ max hk h

#print axioms raw_entries
#print axioms raw_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

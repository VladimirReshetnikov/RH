import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricSchedule

/-! Pay the metric at every raw class. The only tests on the
family of slots are positivity of the trace component count and
the certificates for the changes of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborTraceFamily.Family (subst_width)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborBasisVolume (chain subst_chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def chainsAt (Z : Family) (A : Program) (i x : PTm n) :=
  let y := pairT i x
  lt zero (inst1 A.params.forms y) ⋏ Fm.all (lt (var 0) (inst1 A.counts (pairT (Syn.shift i) (Syn.shift x))) ⟶
    chain (inst2 Z.bases (var 0) (pairT (Syn.shift i) (Syn.shift x))) (Z.width (Syn.shift x)*Syn.shift i))

def chains (Z : Family) (A : Program) (x : PTm n) :=
  Fm.all (lt (var 0) (inst1 A.height (Syn.shift x)) ⟶ chainsAt Z A (var 0) (Syn.shift x))

ipra_subst chainsAt [Syn.subst_shift,Syn.shift_subst,subst_inst1,subst_chain,subst_width]
ipra_subst chains [Syn.subst_shift,Syn.shift_subst,subst_chainsAt,subst_inst1]

theorem raw_chain {Z : Family} {A : Program} {t i x : PTm n} (v : Γ ⊢[PRAAx] chains Z A x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 A.height x)) (ht : Γ ⊢[PRAAx] lt t (inst1 A.counts (pairT i x))) :
    Γ ⊢[PRAAx] chain (inst2 Z.bases t (pairT i x)) (inst1 Z.size (pairT i x)) := by
  have r : Γ ⊢[PRAAx] chainsAt Z A i x := by
    ipra_elim v at i with [hi] using [subst_chainsAt]
  ipra_rw [Z.size_at] using [subst_chain]
  ipra_elim r.andE₂ at t with [ht] using [subst_chain,subst_width,subst_inst1]

theorem funded_level (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (i x : PTm n) :
    let B := (K.schedule Z A seed).sized seed
    (Γ ⊢[PRAAx] K.root Z x) →
    (Γ ⊢[PRAAx] chainsAt Z B i x) →
    (Γ ⊢[PRAAx] K.level Z B i x) := by
  intro B u v
  ipra_enter [ht] with [u,v] using [subst_inst1,subst_root,subst_chainsAt,subst_bounds]
  refine .andI v.andE₁ (K.bounds_of_charge Z _ _ _ _ u ?_
    (le_trans (le_add_right _ _) (K.amount Z A seed _ _ _ ht)))
  have a := v.andE₂
  ipra_elim a at (var 0) with [ht] using [subst_chain,subst_width,subst_inst1]

theorem funded_checks (K : Chart) (Z : Family) (A : Program) (seed : PTm 1) (x : PTm n) :
    let B := (K.schedule Z A seed).sized seed
    (Γ ⊢[PRAAx] K.root Z x) →
    (Γ ⊢[PRAAx] chains Z B x) →
    (Γ ⊢[PRAAx] K.checks Z B x) := by
  intro B u h
  ipra_enter [hi] with [u] using [subst_inst1,subst_root]
  exact K.funded_level Z A seed _ _ u (h.allOpen.wk.impE hi)

#print axioms raw_chain
#print axioms funded_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram.Chart

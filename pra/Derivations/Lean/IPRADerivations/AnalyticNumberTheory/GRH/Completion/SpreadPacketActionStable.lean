import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionAverage

/-! The permutation data of the two level charts imply stability of every orbit-sum kernel. This removes both a commutator hypothesis and a separate test on each translated packet. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPermutationSum (contract subst_contract)
open SpreadSingular (field survivors subst_field subst_survivors)
open SpreadGreedyStack (target)
open SpreadInducedAction (stable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labels (p q : PTm 2) (G y : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶ contract p q (Syn.shift G) (pairT (var 0) (Syn.shift y)))
ipra_subst labels [Syn.subst_shift,Syn.shift_subst]

theorem labels_of_levels (L : Levels n) (ρ σ : PTm 1) (y : PTm n)
    (a : Γ ⊢[PRAAx] inst1 ρ y ≐ L.first)
    (b : Γ ⊢[PRAAx] inst1 σ y ≐ L.second)
    (f : Γ ⊢[PRAAx] L.valid) :
    Γ ⊢[PRAAx] labels (pairDiff ρ σ) (pairRecover ρ σ) (succ (pred L.order)) y := by
  ipra_rw [(Common.pos_of_one_le (L.positive f)).eqSymm] using [subst_labels]
  obtain ⟨p,N,s,q,M,t,k⟩ := L
  unfold labels Levels.order
  unfold Levels.first at a
  unfold Levels.second at b
  unfold Levels.valid at f
  ipra_enter [hg] with [a,b,f] using [subst_contract,subst_survivors,subst_inst1,subst_params,subst_field]
  ipra_scope g sh Δ shifting [p,N,s,q,M,t,k,y]
  exact label_contract ⟨p',N',s',q',M',t',k'⟩ ρ σ g y' a b f hg

theorem kernel_fixed (r p q : PTm 2) (A G K C y : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (a : Γ ⊢[PRAAx] laws r p q G C y)
    (h : Γ ⊢[PRAAx] labels p q G y) :
    Γ ⊢[PRAAx] fixed r (kernel r A G K C y) G K C y := by
  unfold fixed
  ipra_enter [hg] with [a,hk] using [subst_laws,subst_invariant,subst_kernel]
  exact kernel_fixed_at _ _ _ _ _ _ _ _ _ hk a hg (h.allOpen.wk.impE hg)

theorem kernel_stable (r p q : PTm 2) (θ : PTm 1) (A G K C y : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K) (size : Γ ⊢[PRAAx] target y ≐ K*C)
    (hk : Γ ⊢[PRAAx] le one K) (a : Γ ⊢[PRAAx] laws r p q G C y)
    (h : Γ ⊢[PRAAx] labels p q G y) :
    Γ ⊢[PRAAx] stable (operator r θ) (kernel r A G K C y) G (K*C) y :=
  stable_of_fixed _ _ _ _ _ _ _ _ _ key size hk a (kernel_fixed _ _ _ _ _ _ _ _ hk a h)

#print axioms labels_of_levels
#print axioms kernel_fixed
#print axioms kernel_stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

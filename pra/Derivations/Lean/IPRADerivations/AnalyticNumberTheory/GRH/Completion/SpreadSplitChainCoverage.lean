import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitChainCharts

/-! Discharge the basis count at the computed projected lengths.
The checks on the matrix rows supply all three changes of
coordinates, including both computed references. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (columns reverseRows lastDual fixedLast intertwines composes starts
  firstWord placeKey rows word separatesAt subst_placeKey subst_word)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

namespace Charts

variable (c : Charts)

theorem entry (p r k s d l i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let t := pairT l (query p r k s d)
    (Γ ⊢[PRAAx] c.atPlace p (dimension r k) (r+r) t) →
    (Γ ⊢[PRAAx] lt i (lengthAt t)) →
    (Γ ⊢[PRAAx] c.install.item p r k s d l t (lengthAt t) i) := by
  intro t h hi
  have first := vector_spec c.V p (dimension r k) (r+r) t i hi
  have both := pair_spec c.V c.U p (dimension r k) (r+r) t i hp hi
  have a := c.reference_change p r k s d l i _ h first
  have b := c.reference_change p r k s d l i _ h (.andI both.andE₁ both.andE₂.andE₁)
  have here := c.change_at p r k s d l i h hi
  have part := (c.row_at _ _ _ _ _ h hi).andE₂
  ipra_rcases part as ⟨cols,rev,dual,eq,mat,last,sep⟩
  exact .andI cols (.andI rev (.andI a (.andI dual (.andI b (.andI here
    (.andI eq (.andI mat (.andI last sep))))))))

theorem list_at (p r k s d l : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] c.atPlace p (dimension r k) (r+r) (pairT l (query p r k s d))) :
    Γ ⊢[PRAAx] c.install.localTest p r k s d l (chainInput p r k s) := by
  unfold ChainList.localTest
  ipra_enter [hi] with [hp,h] using [subst_atPlace,subst_dimension,subst_query,
    subst_chainInput,subst_item]
  ipra_scope i sh Δ shifting [p,r,k,s,d,l]
  have len := length_at (Γ := Δ) l' (query p' r' k' s' d')
  have a := c.entry p' r' k' s' d' l' i hp h (lt_congr (.eqRefl _) len.eqSymm hi)
  ipra_rw [len] at a using [subst_item]
  exact a

def places (p r k s d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    c.atPlace (Syn.shift p) (dimension (Syn.shift r) (Syn.shift k)) (Syn.shift r+Syn.shift r)
      (pairT (var 0) (query (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift s) (Syn.shift d))))

def tests (p r k s D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    c.places (Syn.shift p) (Syn.shift r) (Syn.shift k) (Syn.shift s) (var 0))

ipra_subst places [Syn.subst_shift,Syn.shift_subst]
ipra_subst tests [Syn.subst_shift,Syn.shift_subst]

theorem coverage (p r k s d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] c.places p r k s d) :
    Γ ⊢[PRAAx] c.install.checks p r k s d (chainInput p r k s) := by
  refine .andI ?_ (chain_count p r k s d pr)
  have hp := pr.andE₁
  ipra_enter [hl] with [hp] using [subst_chainInput,subst_localTest]
  exact c.list_at _ _ _ _ _ _ hp (h.allOpen.wk.impE hl)

theorem counts (p r k s D : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] c.tests p r k s D) :
    Γ ⊢[PRAAx] c.install.counts.tests p r k s D (chainInput p r k s) := by
  refine c.install.count_tests _ _ _ _ _ _ pr ?_
  unfold ChainList.tests
  ipra_enter [hd] with [pr] using [Fermat.subst_prime,subst_chainInput,ChainList.subst_checks]
  exact c.coverage _ _ _ _ _ pr (h.allOpen.wk.impE hd)

#print axioms entry
#print axioms list_at
#print axioms coverage
#print axioms counts

end Charts

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

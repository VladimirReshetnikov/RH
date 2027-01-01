import IPRADerivations.Combinatorics.WeightedTests.PermutationParameter
import IPRADerivations.Core.Pigeonhole
import IPRADerivations.Core.EvalTactics

/-! # A one-sided inverse on a finite interval is two-sided

If τ maps [0,N) into itself and σ(τ(j)) = j there, append a chosen
i < N to the N values of τ. The pigeonhole collision must use this
last term because τ is injective. Thus i = τ(j) for some j < N,
which also shows σ(i) < N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Permutation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Pigeonhole (pigeonhole phpI phpJ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {σ τ : PTm 2} {N i j v : PTm n}

theorem invAll_at (h : Γ ⊢[PRAAx] invAll σ τ N v) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] lt (inst2 τ j v) N ⋏ (inst2 σ (inst2 τ j v) v ≐ j) := by
  ipra_elim h at j with [hj] using [invAll,subst_inst2]

private def extendBy (τ : PTm 2) : PTm 2 :=
  let p := fstT (var 1)
  let b := sg (monus (fstT p) (var 0))
  b * inst2 τ (var 0) (sndT p) + monus one b * sndT (var 1)

private theorem extendBy_at (τ : PTm 2) (N v i j : PTm n) :
    let b := sg (monus N j)
    Γ ⊢[PRAAx] inst2 (extendBy τ) j (pairT (pairT N v) i) ≐
      b * inst2 τ j v + monus one b * i := by
  dsimp only
  ipra_eval! [extendBy,sg,subst_inst2]

private theorem extendBy_before (τ : PTm 2) (v i : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 (extendBy τ) j (pairT (pairT N v) i) ≐ inst2 τ j v := by
  refine (extendBy_at _ _ _ _ _).eqTrans ?_
  have e := (Common.congrSg (Common.monus_succ_of_lt hj)).eqTrans (sg_succ _)
  ipra_rw [e,monus_self]
  ipra_ring

private theorem extendBy_after (τ : PTm 2) (v i : PTm n) (hj : Γ ⊢[PRAAx] le N j) :
    Γ ⊢[PRAAx] inst2 (extendBy τ) j (pairT (pairT N v) i) ≐ i := by
  refine (extendBy_at _ _ _ _ _).eqTrans ?_
  have e := (Common.congrSg hj).eqTrans sg_zero
  ipra_rw [e,monus_zero]
  ipra_ring

private theorem extendBy_range (h : Γ ⊢[PRAAx] invAll σ τ N v) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rangeAll (extendBy τ) N (pairT (pairT N v) i) := by
  unfold rangeAll
  ipra_enter with [h,hi] using [subst_invAll,subst_inst2]
  ipra_scope j sh Δ shifting [N]
  ipra_cases lt_or_le j N' as [hj,hj] with [h,hi]
  · exact lt_congr (extendBy_before _ _ _ hj).eqSymm (.eqRefl _) (invAll_at h hj).andE₁
  · exact lt_congr (extendBy_after _ _ _ hj).eqSymm (.eqRefl _) hi

theorem inverse_at (h : Γ ⊢[PRAAx] invAll σ τ N v) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 σ i v) N ⋏ (inst2 τ (inst2 σ i v) v ≐ i) := by
  let x := pairT (pairT N v) i
  let a := phpI (extendBy τ) N x
  let b := phpJ (extendBy τ) N x
  have collision := pigeonhole (extendBy_range h hi)
  have hab : Γ ⊢[PRAAx] lt a b := collision.andE₁
  have ha : Γ ⊢[PRAAx] lt a N := lt_of_lt_of_le hab collision.andE₂.andE₁
  have ea := (invAll_at h ha).andE₂
  have e : Γ ⊢[PRAAx] inst2 τ a v ≐ inst2 (extendBy τ) b x :=
    (extendBy_before τ v i ha).eqSymm.eqTrans collision.andE₂.andE₂
  ipra_cases lt_or_le b N as [hb,hb] with [h,hab,ha,ea,e]
  · have same := e.eqTrans (extendBy_before τ v i hb)
    have eq := ea.eqSymm.eqTrans ((congrInst2 σ same (.eqRefl v)).eqTrans (invAll_at h hb).andE₂)
    exact lt_irrefl b _ (lt_congr eq (.eqRefl _) hab)
  · have hit := e.eqTrans (extendBy_after τ v i hb)
    have value := (congrInst2 σ hit.eqSymm (.eqRefl v)).eqTrans ea
    exact .andI (lt_congr value.eqSymm (.eqRefl _) ha)
      ((congrInst2 τ value (.eqRefl v)).eqTrans hit)

theorem invAll_swap (h : Γ ⊢[PRAAx] invAll σ τ N v) :
    Γ ⊢[PRAAx] invAll τ σ N v := by
  unfold invAll
  ipra_enter [hi] with [h] using [subst_invAll]
  exact inverse_at h hi

theorem covers_of_invAll (h : Γ ⊢[PRAAx] invAll σ τ N v) :
    Γ ⊢[PRAAx] covers σ N N v := by
  unfold covers
  ipra_enter [hi] with [h] using [subst_invAll]
  exact (inverse_at h hi).andE₁

theorem retAll_of_invAll (h : Γ ⊢[PRAAx] invAll σ τ N v) :
    Γ ⊢[PRAAx] retAll σ τ N v := by
  unfold retAll
  ipra_enter [hi] with [h] using [subst_invAll]
  exact (inverse_at h hi).andE₂

#print axioms invAll_at
#print axioms extendBy_at
#print axioms extendBy_before
#print axioms extendBy_after
#print axioms extendBy_range
#print axioms inverse_at
#print axioms invAll_swap
#print axioms covers_of_invAll
#print axioms retAll_of_invAll

end LeanProofs.IPRA.Permutation

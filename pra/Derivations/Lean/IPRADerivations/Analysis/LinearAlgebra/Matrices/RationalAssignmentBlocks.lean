import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAssignmentPair

/-! # Derive all the leading-block tests from the vacant place

The same two action tables and the same vacant position work at
every width. Each input is padded to a common capacity M. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.RationalNaturalKernel.KernelWitness

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot (pairing evaluations subst_evaluations)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W : KernelWitness} {p V : PTm 2} {q d G M f L u z j t k a x ρ : PTm n}

def pairings (W : KernelWitness) (p V : PTm 2) (G q d u M j z t k a : PTm n) :=
  evaluations pairing (orbit V primal) (orbit V dual) W.rows G q k (atPlace j M z t) a ⋏
    Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
      geometry p V (Syn.shift G) (Syn.shift q) (Syn.shift d) (Syn.shift u) (Syn.shift M)
        (Syn.shift j) (Syn.shift z) (Syn.shift t) (Syn.shift k) (Syn.shift a) (var 0))

def widthTests (W : KernelWitness) (p V : PTm 2) (G q d u M j z t k : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    W.pairings p V (Syn.shift G) (Syn.shift q) (Syn.shift d) (Syn.shift u) (Syn.shift M)
      (Syn.shift j) (Syn.shift z) (Syn.shift t) (Syn.shift k) (var 0))

def atPlaceTests (W : KernelWitness) (p V : PTm 2) (G q d u M j z t ρ : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift ρ)) ⟶
    W.widthTests p V (Syn.shift G) (Syn.shift q) (Syn.shift d) (Syn.shift u) (Syn.shift M)
      (Syn.shift j) (Syn.shift z) (Syn.shift t) (var 0))

ipra_subst pairings [Syn.subst_shift,Syn.shift_subst]
ipra_subst widthTests [Syn.subst_shift,Syn.shift_subst]
ipra_subst atPlaceTests [Syn.subst_shift,Syn.shift_subst]

variable (hp : Γ ⊢[PRAAx] prime q)
    (hM : Γ ⊢[PRAAx] le one M)
    (act : Γ ⊢[PRAAx] laws p V G (radix M) f L u z)
    (small : Γ ⊢[PRAAx] lt (size (radix M) f x) f)

include hp hM act small

theorem vector_of_pairings (cap : Γ ⊢[PRAAx] le (pw q k) M)
    (ha : Γ ⊢[PRAAx] lt a (pw q k))
    (h : Γ ⊢[PRAAx] W.pairings p V G q d u M (firstVacant (radix M) f x) z t k a) :
    Γ ⊢[PRAAx] W.atVector p (fixer V) rank (refineAt primal) (refineAt dual) pairing
      (orbit V primal) (orbit V dual) (pred (pw (radix M) f)) G (pw q k) (pw q d) q u
      (params (radix M) f z) x k (atPlace (firstVacant (radix M) f x) M z t) a := by
  refine .andI h.andE₁ ?_
  ipra_enter [hb] with [hp,hM,act,small,cap,ha] using [subst_prime,subst_laws,subst_size,
    subst_radix,subst_params,subst_atPlace,subst_firstVacant,subst_refinements,subst_pairT]
  have v := h.andE₂.allOpen.wk.impE hb
  simp only [Syn.shift,subst_firstVacant,subst_radix] at v
  exact refinements_at_place hp hM act small (lt_of_lt_of_le ha cap) (lt_of_lt_of_le hb cap) v

theorem block_of_widthTests (cap : Γ ⊢[PRAAx] le (pw q k) M)
    (h : Γ ⊢[PRAAx] W.widthTests p V G q d u M (firstVacant (radix M) f x) z t k) :
    Γ ⊢[PRAAx] W.block p (fixer V) rank (refineAt primal) (refineAt dual) pairing
      (orbit V primal) (orbit V dual) (pred (pw (radix M) f)) G q d u
      (params (radix M) f z) x (atPlace (firstVacant (radix M) f x) M z t) k := by
  unfold block
  ipra_enter [ha] with [hp,hM,act,small,cap] using [subst_prime,subst_laws,subst_size,subst_radix,
    subst_params,subst_atPlace,subst_firstVacant,subst_atVector]
  have v := h.allOpen.wk.impE ha
  simp only [Syn.shift,subst_firstVacant,subst_radix] at v
  exact vector_of_pairings hp hM act small cap ha v

theorem blocks_of_place (cap : Γ ⊢[PRAAx] le (pw q ρ) M)
    (h : Γ ⊢[PRAAx] W.atPlaceTests p V G q d u M (firstVacant (radix M) f x) z t ρ) :
    Γ ⊢[PRAAx] W.blocks p (fixer V) rank (refineAt primal) (refineAt dual) pairing
      (orbit V primal) (orbit V dual) (pred (pw (radix M) f)) G q (succ ρ) d u
      (params (radix M) f z) x (atPlace (firstVacant (radix M) f x) M z t) := by
  unfold blocks
  ipra_enter [hk] with [hp,hM,act,small,cap] using [subst_prime,subst_laws,subst_size,subst_radix,
    subst_params,subst_atPlace,subst_firstVacant,subst_block]
  have v := h.allOpen.wk.impE hk
  simp only [Syn.shift,subst_firstVacant,subst_radix] at v
  have pos := le_trans Common.one_le_two hp.andE₁
  exact block_of_widthTests hp hM act small (le_trans (pw_le_pw_exp pos (Order.le_of_lt_succ hk)) cap) v

#print axioms blocks_of_place

end LeanProofs.IPRA.Analysis.RationalNaturalKernel.KernelWitness

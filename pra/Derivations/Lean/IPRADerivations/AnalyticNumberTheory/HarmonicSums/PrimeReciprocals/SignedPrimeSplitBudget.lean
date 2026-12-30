import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeHeight
import IPRADerivations.Foundations.MaximalContexts.Instances
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Split a signed prime total between two budgets

Fix a signed total T and a multiplicity u. A contribution x to the
first account leaves T − u x for the second. Increasing x helps
the second inequality, even if some entries of either row are negative. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra


open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory all_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open Primes (prime)
open GRH.TerminalGainWeight (column)
open GRH.TerminalDeterminantProduct (primeMajorant weighted_column_le)

variable {Γ : List (Fm PTm 1)} {s : Scale} {A V R : ZB} {u : PTm 1} {x y H J T : ZT 1}

theorem total_of_prime_equality {M L : PTm 1} (hw : s.w = column M L)
    (left : Γ ⊢[PRAAx] primeMajorant A V s.N) (right : Γ ⊢[PRAAx] primeMajorant V A s.N) :
    Γ ⊢[PRAAx] ZT.eq (total s A) (total s V) := by
  unfold total
  rw [hw]
  exact IntOrder.zle_antisym (weighted_column_le _ _ _ _ _ left) (weighted_column_le _ _ _ _ _ right)

theorem total_eq_in_model {M : PRAModel} {x : M.V} {S : Scale} {j l : PTm 1} (gen : Generated M x) (hw : S.w = column j l) (A B : ZB)
    (read : ∀ p, lt p S.N ∈ theory M x → prime p ∈ theory M x →
      ZT.eq (A.val p (var 0)) (B.val p (var 0)) ∈ theory M x) :
    ZT.eq (total S A) (total S B) ∈ theory M x := by
  have pair : primeMajorant A B S.N ∈ theory M x ∧ primeMajorant B A S.N ∈ theory M x := by
    simp only [primeMajorant,all_iff gen,Fm.subst_imp,subst_lt,Fermat.subst_prime,
      ZT.subst_zle,ZB.subst_val,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    constructor
    · intro p hi hp
      change zle (A.val p (var 0)) (B.val p (var 0)) ∈ theory M x
      ipra_derive [eq := read p hi hp]
      ipra_zle 0 with -ZT.toZ_eq eq
    · intro p hi hp
      change zle (B.val p (var 0)) (A.val p (var 0)) ∈ theory M x
      ipra_derive [eq := read p hi hp]
      ipra_zle 0 with ZT.toZ_eq eq
  obtain ⟨left,right⟩ := pair
  ipra_derive [left,right]
  exact total_of_prime_equality hw left right

def splitBudget (s : Scale) (u : PTm 1) (T x H J : ZT 1) :=
  zle (ZT.ofNat (s.K*s.U)*x) (ZT.ofNat (s.K*s.c)*H) ⋏
  zle (ZT.ofNat (s.K*s.U)*T) (ZT.ofNat (s.K*s.c)*J + ZT.ofNat (u*s.K*s.U)*x)

theorem split_iff (price : Γ ⊢[PRAAx] ZT.eq T (total s V + ZT.ofNat u*total s A)) :
    (Γ ⊢[PRAAx] bound s (ZT.ofNat zero) A H ⋏ bound s (ZT.ofNat zero) V J) ↔
    (Γ ⊢[PRAAx] splitBudget s u T (total s A) H J) := by
  unfold splitBudget bound
  constructor
  · intro h
    refine .andI ?_ ?_
    · ipra_zle zsl h.andE₁
    · ipra_zle zsl h.andE₂ with -𝔞 (s.K*s.U)*ZT.toZ_eq price
  · intro h
    refine .andI ?_ ?_
    · ipra_zle zsl h.andE₁
    · ipra_zle zsl h.andE₂ with 𝔞 (s.K*s.U)*ZT.toZ_eq price

theorem increase_first (h : Γ ⊢[PRAAx] splitBudget s u T x H J)
    (xy : Γ ⊢[PRAAx] zle x y)
    (limit : Γ ⊢[PRAAx] zle (ZT.ofNat (s.K*s.U)*y) (ZT.ofNat (s.K*s.c)*H)) :
    Γ ⊢[PRAAx] splitBudget s u T y H J := by
  unfold splitBudget at h
  refine .andI limit ?_
  ipra_zle zsl h.andE₂ + 𝔞 (u*s.K*s.U)*zsl xy

theorem split_of_eq (eq : Γ ⊢[PRAAx] ZT.eq y x)
    (paid : Γ ⊢[PRAAx] splitBudget s u T x H J) :
    Γ ⊢[PRAAx] splitBudget s u T y H J := by
  unfold splitBudget at paid ⊢
  refine .andI ?_ ?_
  · ipra_zle zsl paid.andE₁ with -𝔞 (s.K*s.U)*ZT.toZ_eq eq
  · ipra_zle zsl paid.andE₂ with 𝔞 (u*s.K*s.U)*ZT.toZ_eq eq

theorem combined_limit (h : Γ ⊢[PRAAx] splitBudget s u T x H J) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (s.K*s.U)*T) (ZT.ofNat (s.K*s.c)*(J+ZT.ofNat u*H)) := by
  unfold splitBudget at h
  ipra_zle zsl h.andE₂ + 𝔞 u*zsl h.andE₁

#print axioms total_of_prime_equality
#print axioms total_eq_in_model
#print axioms split_iff
#print axioms increase_first
#print axioms split_of_eq
#print axioms combined_limit

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

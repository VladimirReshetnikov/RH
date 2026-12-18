import IPRADerivations.Analysis.Polynomials.Horner.SparseMatrices.Monomial

/-!
# Adding a term to a matrix polynomial

Inserting a single term of exponent e<N adds C·Aᵉ to the
right Horner value, even when a coefficient at e is already present.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalBlockTriangular
open RationalCyclicAction (power)
open RationalLocalExceptional (matMul_add_left)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {m x y C A e k t N : PTm n}

def inserts (m N x y C e : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ matEq (entry (Syn.shift y) (var 0))
    (matAdd (entry (Syn.shift x) (var 0)) (slot (Syn.shift m) (Syn.shift C) (Syn.shift e) (var 0))
      (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))
ipra_subst inserts [subst_matEq,subst_entry,subst_matAdd,subst_slot,Syn.subst_shift,Syn.shift_subst]

theorem inserts_at (q : Γ ⊢[PRAAx] inserts m N x y C e) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] matEq (entry y k) (matAdd (entry x k) (slot m C e k) m m) m m := by
  ipra_elim q at k with [hk] using [inserts,subst_matEq,subst_entry,subst_matAdd,subst_slot]

private theorem swap (a b c d m : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matAdd a b m m) (matAdd c d m m) m m)
      (matAdd (matAdd a c m m) (matAdd b d m m) m m) m m := by
  refine matEq_trans (matAdd_assoc _ _ _ _ _)
    (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) ?_) (matEq_symm (matAdd_assoc _ _ _ _ _)))
  exact matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _))
    (matEq_trans (matAdd_congr_matEq (matAdd_comm _ _ _ _) (matEq_refl _ _ _)) (matAdd_assoc _ _ _ _ _))

private theorem step (hN : Γ ⊢[PRAAx] le one N) (q : Γ ⊢[PRAAx] inserts m N x y C e)
    (ht : Γ ⊢[PRAAx] lt t N)
    (ih : Γ ⊢[PRAAx] matEq (point m N y A t)
      (matAdd (point m N x A t) (tail m C e A (monus N t)) m m) m m) :
    Γ ⊢[PRAAx] matEq (point m N y A (succ t))
      (matAdd (point m N x A (succ t)) (tail m C e A (monus N (succ t))) m m) m m := by
  have h := Common.monus_succ_lt _ _ ht
  ipra_rw [Common.monus_succ_of_lt ht] at ih using [subst_matEq,subst_matAdd,subst_tail]
  ipra_rw [point_step m y A t hN,point_step m x A t hN,← monus_succ N t] using
    [subst_matEq,subst_matAdd,subst_entry]
  exact matEq_trans (matAdd_congr_matEq (inserts_at q h)
    (matEq_trans (matMul_congr_left _ _ _ _ ih) (matMul_add_left _ _ _ _ _ _)))
    (matEq_trans (swap _ _ _ _ _) (matAdd_congr_matEq (matEq_refl _ _ _) (tail_step _ _ _ _ _)))

private theorem at_stage (A : PTm n) (q : Γ ⊢[PRAAx] inserts m N x y C e)
    (he : Γ ⊢[PRAAx] lt e N) (ht : Γ ⊢[PRAAx] le t N) :
    Γ ⊢[PRAAx] matEq (point m N y A t)
      (matAdd (point m N x A t) (tail m C e A (monus N t)) m m) m m := by
  have hN := le_trans (Common.one_le_succ _) he
  ipra_binduct_upto t using [subst_matEq,subst_point,subst_matAdd,subst_tail]
  · ipra_rw [monus_zero,tail_empty m C A he] using [subst_matEq,subst_matAdd,subst_tail]
    exact matEq_trans (point_zero _ _ _ hN)
      (matEq_symm (matEq_trans (matAdd_zero_right _ _ _) (point_zero _ _ _ hN)))
  · ipra_step [ih,hk] with [q,hN,ht] using [subst_matEq,subst_point,subst_matAdd,subst_tail,subst_inserts]
    exact step hN q (lt_of_lt_of_le hk ht) ih

theorem point_insert (A : PTm n) (q : Γ ⊢[PRAAx] inserts m N x y C e)
    (he : Γ ⊢[PRAAx] lt e N) :
    Γ ⊢[PRAAx] matEq (point m N y A N)
      (matAdd (point m N x A N) (matMul C (power A m e) m m m) m m) m m := by
  have a := at_stage A q he (le_refl _)
  ipra_rw [monus_eq_zero_of_eq (.eqRefl N),tail_zero] at a using [subst_matEq,subst_matAdd,subst_tail]
  exact a

#print axioms inserts_at
#print axioms point_insert

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Sparse

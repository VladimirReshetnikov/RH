import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLocalUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPivotColumns

/-! Assemble the inverse-row test at an actual place. The local
mark determines the desired coordinate and the reverse row
determines the available unit. Each is read through the same
decoded record as in the packed label. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisProgram

open_ipra
open SpreadNeighborBasisChange (Basis size inverse)
open SpreadNeighborGenerator (position subst_position inside)
open SpreadNeighborCodeExt (decoded localBasis repack)
open SpreadNeighborLocalUnit (pivot subst_pivot row)
open SpreadNeighborPivotColumns (matrix action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def target (v : PTm 2) (P I : PTm 1) : PTm 1 :=
  position v (inst1 P (var 0)) (inst1 I (var 0)) (var 0)

def source (r : PTm 2) (P I : PTm 1) : PTm 1 :=
  pivot r (inst1 P (var 0)) (inst1 I (var 0)) (var 0)

def assembled (v w : PTm 2) (P I K : PTm 1) : Basis :=
  ⟨P,I,v,matrix w P (target v P I) K,w⟩

def prepared (H : Basis) (P I : PTm 1) : Basis :=
  let w := row H.row P I
  ⟨P,I,H.mark,matrix (decoded w) P (target (decoded H.mark) P I) (source H.row P I),w⟩

variable {p i z : PTm n} {P I : PTm 1}

theorem target_at (v : PTm 2) (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i) :
    Γ ⊢[PRAAx] inst1 (target v P I) z ≐ position v p i z := by
  change Γ ⊢[PRAAx] Syn.subst ![z] (target v P I) ≐ _
  simp only [target,subst_position,subst_inst1,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [a,b] using [subst_position]

theorem source_at (r : PTm 2) (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i) :
    Γ ⊢[PRAAx] inst1 (source r P I) z ≐ pivot r p i z := by
  change Γ ⊢[PRAAx] Syn.subst ![z] (source r P I) ≐ _
  simp only [source,subst_pivot,subst_inst1,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [a,b] using [subst_pivot]

def unitAt (w : PTm 2) (k z p : PTm n) :=
  gcd (inst2 w k z) (p*p) ≐ one

theorem subst_unitAt {m : ℕ} (σ : Fin n → PTm m) (w : PTm 2) (k z p : PTm n) :
    (unitAt w k z p).subst σ = unitAt w (Syn.subst σ k) (Syn.subst σ z) (Syn.subst σ p) := by
  simp only [unitAt,Fm.subst_eq,SpreadNeighborIdeal.subst_gcd,PTm.subst_mul,subst_inst2,one,
    PTm.subst_succ,PTm.subst_zero]

theorem checked (v w : PTm 2) (K : PTm 1) {k : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (e : Γ ⊢[PRAAx] inst1 K z ≐ k) (hk : Γ ⊢[PRAAx] lt k (succ i))
    (hu : Γ ⊢[PRAAx] gcd (inst2 w k z) (p*p) ≐ one) :
    Γ ⊢[PRAAx] inverse (assembled v w P I K) p i z := by
  have q := target_at v a b
  change Γ ⊢[PRAAx] unitAt w k z p at hu
  ipra_enter [ht] with [hp,a,q,e,hk,hu] using
    [subst_inst1,subst_position,subst_unitAt]
  exact action w _ _ K hp a q e (inside v _ _ _) hk ht hu

theorem ready (H : Basis) (l d y : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (a : Γ ⊢[PRAAx] inst1 P (pairT l (pairT d y)) ≐ p)
    (b : Γ ⊢[PRAAx] inst1 I (pairT l (pairT d y)) ≐ i)
    (a' : Γ ⊢[PRAAx] inst1 P (pairT l (pairT (repack d) y)) ≐ p)
    (b' : Γ ⊢[PRAAx] inst1 I (pairT l (pairT (repack d) y)) ≐ i) :
    let B := localBasis (prepared H P I)
    let u := pairT l (pairT d y)
    Γ ⊢[PRAAx] size B p i u ⋏ inverse B p i u :=
  .andI (.andI a b)
    (checked (decoded H.mark) (decoded (row H.row P I)) (source H.row P I) hp.andE₁ a b
      (source_at H.row a b) (SpreadNeighborLocalUnit.inside H.row _ _ _)
      (SpreadNeighborLocalUnit.unit H.row P I _ _ _ _ _ hp a' b'))

#print axioms ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBasisProgram

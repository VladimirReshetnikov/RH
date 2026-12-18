import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEulerProduct

/-!
# Exact valuation after adjoining the first Euler product

If the predicted valuation v(X)+2r v(I−B) is below the precision
of A≡B and Q≡I, adjoining the r paired factors to X realizes this
prediction. The zero-length case works even when B=I.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLocalEuler

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalCyclicAction (difference commutes)
open RationalCyclotomicLattice (action localValue subst_localValue valid_of_action localValue_mul)
open RationalLatticeDivisibility (distance gauge_congr)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H A V B Q R E r M X Y : PTm n}

def target (p U m H X B r : PTm n) := valAdd (localValue p U m H X) (cost p U m H B r)
ipra_subst target [subst_valAdd,subst_localValue,subst_cost]

theorem target_strict (hr : Γ ⊢[PRAAx] le one r)
    (lt : Γ ⊢[PRAAx] valLT (target p U m H X B r) M) :
    Γ ⊢[PRAAx] valLT (localValue p U m H (difference B m)) M :=
  valLT_of_le_of_lt (valLE_trans (valAdd_le_left _ _)
    (valLE_trans (valNatMul_one (twice p U m H B)).andE₂ (valLE_trans
      (valNatMul_le_of_le_nat _ hr) (valAdd_le_right _ _)))) lt

theorem transfer (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H)
    (v : Γ ⊢[PRAAx] unimodular p A V m) (q : Γ ⊢[PRAAx] unimodular p Q R m)
    (c : Γ ⊢[PRAAx] commutes A (difference U m) m) (cq : Γ ⊢[PRAAx] commutes Q (difference U m) m)
    (b : Γ ⊢[PRAAx] integralRect p B m m) (x : Γ ⊢[PRAAx] integralRect p X m m)
    (y : Γ ⊢[PRAAx] integralRect p Y m m)
    (eq : Γ ⊢[PRAAx] matEq Y (matMul X (product A V Q R m E r) m m m) m m)
    (lt : Γ ⊢[PRAAx] valLT (target p U m H X B r) M)
    (near : Γ ⊢[PRAAx] valLE M (distance p (difference U m) m (pred p*pw p H) A B))
    (small : Γ ⊢[PRAAx] valLE M (localValue p U m H (difference Q m))) :
    Γ ⊢[PRAAx] valEq (localValue p U m H Y) (target p U m H X B r) := by
  have a := valid_of_action hp u
  ipra_cases zero_or_succ r as [z,s] with [hp,u,dim,v,q,c,cq,b,x,y,eq,lt,near,small,a]
  · ipra_rw [z,product_zero] at eq using [subst_matEq,subst_matMul,subst_product]
    unfold target cost
    ipra_rw [z,valNatMul_zero] using [subst_valEq,subst_valAdd,subst_valNatMul]
    exact valEq_trans (gauge_congr a y x (matEq_trans eq (matMul_id_right _ _ _)))
      (valEq_symm (valAdd_zero_right _))
  · have e := product_value E r hp u dim v q c cq b
      (target_strict (Common.one_le_of_pos s) lt) near small
    have i := integralRect_matMul _ _ _ _ _ _ hp x e.andE₁
    exact valEq_trans (gauge_congr a y i eq)
      (valEq_trans (localValue_mul hp u dim e.andE₂.andE₁ x e.andE₁)
        (valAdd_congr (valEq_refl _) e.andE₂.andE₂))

#print axioms target_strict
#print axioms transfer

end LeanProofs.IPRA.Analysis.RationalLocalEuler

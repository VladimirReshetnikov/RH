import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicAverage.Array

/-!
# A common grid column with small total cost

Sum the bounds from adaptive division over all rows, paying the
grid charge times the sum of their last indices. The common level
ensures this aggregate charge is at most M/C. Transpose and choose
a column of minimum total clipped valuation.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

open_ipra
open PrimePowerGauss (denom denom_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X T : PTm 2} {p U m H h N z K k C J : PTm n}

private theorem append (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (hk : Γ ⊢[PRAAx] lt k K)
    (ih : Γ ⊢[PRAAx] valLE (rows X T p U m H h N z k)
      (valAdd (valNatMul (pw p h) (valSum T k z))
        (valNatMul (degree X p U m H h N z k) (charge p h)))) :
    Γ ⊢[PRAAx] valLE (rows X T p U m H h N z (succ k))
      (valAdd (valNatMul (pw p h) (valSum T (succ k) z))
        (valNatMul (degree X p U m H h N z (succ k)) (charge p h))) := by
  have a := ready_at s hk
  have b := valLE_trans (row_at_index X T p U m H h N z k).andE₁ (total_bound a.andE₁ a.andE₂)
  unfold rows
  ipra_rw [valSum_succ,valSum_succ,degree_succ] using [subst_valLE,subst_valAdd,subst_valNatMul]
  exact valLE_trans (SymmetricLoss.pair ih b)
    (valAdd_mono (valNatMul_distrib_add _ _ _).andE₂ (valNatMul_add _ _ _).andE₂)

theorem rows_bound (s : Γ ⊢[PRAAx] ready X T p U m H h N z K) :
    Γ ⊢[PRAAx] valLE (rows X T p U m H h N z K)
      (valAdd (valNatMul (pw p h) (valSum T K z))
        (valNatMul (degree X p U m H h N z K) (charge p h))) := by
  ipra_induct_upto K (valLE_QF _ _) using
    [subst_valLE,subst_rows,subst_valAdd,subst_valNatMul,subst_valSum,subst_degree,subst_charge]
  · exact valLE_trans (valEq_of_eq (valSum_zero _ _)).andE₁ (valLE_zero_left _)
  · ipra_step [ih,hk] with [s] using
      [subst_ready,subst_valLE,subst_rows,subst_valAdd,subst_valNatMul,subst_valSum,subst_degree,subst_charge]
    exact append s hk ih

theorem aggregate_charge (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (small : Γ ⊢[PRAAx] lt (p*C*(h+two)*J) (denom p h)) :
    Γ ⊢[PRAAx] valLE (valNatMul J (charge p h)) (valNatMul (pw p h) (valFin one C)) := by
  have hd := denom_pos h hp
  refine valLE_trans (valNatMul_mul _ _ _).andE₂ (valLE_trans
    (valNatMul_valFin _ _ hd).andE₁ (valLE_trans ?_ (valNatMul_valFin _ _ hC).andE₂))
  exact valLE_valFin _ _ _ _ hd hC (by ipra_le 𝔞 (pw p h)*sl (le_of_lt small))

theorem common_column (hp : Γ ⊢[PRAAx] le two p) (hC : Γ ⊢[PRAAx] le one C)
    (s : Γ ⊢[PRAAx] ready X T p U m H h N z K)
    (small : Γ ⊢[PRAAx] lt (p*C*(h+two)*degree X p U m H h N z K) (denom p h)) :
    let i := select X T p U m H h N z K
    Γ ⊢[PRAAx] valLE (cost X T p U m H h N z K i) (valAdd (valSum T K z) (valFin one C)) :=
  select_le hp (valLE_trans (rows_bound s)
    (valLE_trans (valAdd_mono (valLE_refl _) (aggregate_charge hp hC small))
      (valNatMul_distrib_add _ _ _).andE₂))

#print axioms rows_bound
#print axioms common_column

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicAverage

import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitRows
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitIndices

/-! A generator of the polynomial field. For m the maximal
order, summing (x g^j)^i over the m by m square leaves m at
column zero. Hence some x g^j is one and the distance map
injects all the nonzero words into the first m indices. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x : PTm n}

theorem single_orbit (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] member p d x) :
    Γ ⊢[PRAAx] least p d H (maximal p d H) x ≐ one := by
  refine le_antisymm ?_ ?_
  · ipra_cases (lt_or_le one (least p d H (maximal p d H) x)) as [miss,yes] with [h,hx]
    · have r := orbit_sum h hx.andE₁
      dsimp only at r
      exact .botE _ ((characteristic h).impE (r.eqSymm.eqTrans (vanishing_rows h hx miss _)))
    · exact yes
  · refine le_congr (.eqRefl _) (arrive h (maximal p d H) x) ?_
    exact OrderTactics.one_le_of_ne_zero (closed h hx (power_mem h (maximal_mem h) _)).andE₂

theorem full_order (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] exponent p d H ≐ size p d := by
  refine le_antisymm (exponent_le h) ?_
  ipra_cases (lt_or_le (exponent p d H) (size p d)) as [small,ok] with [h]
  · ipra_obtain ⟨ij,hj,e⟩ := Pigeonhole.pigeonhole (lengths_bound h (maximal p d H))
    have b := lt_of_le_of_lt hj small
    have x := from_index h (lt_of_lt_of_le ij (le_of_lt b))
    have y := from_index h b
    have eq := recover h (maximal_mem h) x.andE₁ y.andE₁
      ((single_orbit h x).eqTrans (single_orbit h y).eqSymm)
      ((lengths_at _ _ _ _ _).eqSymm.eqTrans (e.eqTrans (lengths_at _ _ _ _ _)))
    exact .botE _ ((Common.ne_of_lt ij).impE (succ_inj eq))
  · exact ok

theorem cyclic (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] generator p d H (maximal p d H) :=
  .andI (maximal_mem h) (full_order h)

#print axioms single_orbit
#print axioms full_order
#print axioms cyclic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

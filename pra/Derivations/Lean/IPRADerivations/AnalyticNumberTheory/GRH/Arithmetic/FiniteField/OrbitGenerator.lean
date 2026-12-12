import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Orders

/-! A power of a generator at any unit exponent still generates
the field's multiplicative group. Cancellation takes place in the
divisibility statement, so the order-one case is included. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H g a : PTm n}

theorem unit_power (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (unit : Γ ⊢[PRAAx] gcd a (size p d) ≐ one) :
    Γ ⊢[PRAAx] generator p d H (power p d H g a) := by
  let x := power p d H g a
  have hx := power_mem h hg.andE₁ a
  have ord := order_pos (Γ := Γ) p d H x
  have t := divisible h hg.andE₁ ((power_mul h hg.andE₁.andE₁ a (order p d H x)).eqTrans (cycle h hx).andE₂)
  have u := Common.pos_of_one_le (order_pos (Γ := Γ) p d H g)
  ipra_rw [hg.andE₂.eqSymm] at unit
  have z := DiophantineNumberTheory.Coprime.gauss u (gcd_comm_one u unit) t
  refine .andI hx (le_antisymm (minimal _ _ _ _ _ (size_pos h) (fermat h hx)) ?_)
  exact le_congr hg.andE₂ (.eqRefl _) (minimal _ _ _ _ _ ord (returns_of_dvd h hg.andE₁ z))

#print axioms unit_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

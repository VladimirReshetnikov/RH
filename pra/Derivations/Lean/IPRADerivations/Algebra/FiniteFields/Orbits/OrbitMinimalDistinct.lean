import IPRADerivations.Algebra.FiniteFields.Orbits.OrbitMinimalFrobenius

/-! # Distinct conjugates up to the minimal degree

A collision would give a positive return time smaller than the
minimal degree, by shifting both sides around the same cycle. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x e w i j : PTm n}

theorem compose (h : Γ ⊢[PRAAx] valid p d H) (hx : Γ ⊢[PRAAx] lt x (pw p d)) (i j : PTm n) :
    Γ ⊢[PRAAx] conjugate p d H (conjugate p d H x i) j ≐ conjugate p d H x (i+j) := by
  unfold conjugate
  ipra_rw [pw_add,power_mul h hx] using [subst_power]

theorem distinct (h : Γ ⊢[PRAAx] relation p d H x e w)
    (ij : Γ ⊢[PRAAx] lt i j) (je : Γ ⊢[PRAAx] lt j e) :
    Γ ⊢[PRAAx] neg (conjugate p d H x i ≐ conjugate p d H x j) := by
  have f := h.andE₁
  have hx := h.andE₂.andE₁
  have a := eq_add_of_le (le_of_lt ij)
  have b := eq_add_of_le (le_of_lt (lt_of_lt_of_le ij (le_of_lt je)))
  have gap := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ ij)
  have small := lt_of_le_of_lt (Common.monus_le_self j i) je
  have ea : Γ ⊢[PRAAx] j + monus e i ≐ e + monus j i :=
    (congrAdd a (.eqRefl _)).eqTrans
      ((add_right_comm _ _ _).eqTrans (congrAdd b.eqSymm (.eqRefl _)))
  have c := compose f hx j (monus e i)
  ipra_rw [ea,← compose f hx e,period h] at c using [subst_conjugate]
  have t := compose f hx i (monus e i)
  ipra_rw [b.eqSymm,period h] at t using [subst_conjugate]
  have pos := Common.pos_of_one_le h.andE₂.andE₂.andE₁
  ipra_enter [eq] with [h,t,c,pos,gap,small]
  ipra_rw [eq] at t using [subst_conjugate]
  have div := degree_dvd h (c.eqSymm.eqTrans t)
  exact le_lt_absurd _ (le_congr pos.eqSymm (.eqRefl _) (dvd_le (dvd_congr_left pos div) gap)) small

theorem injective (h : Γ ⊢[PRAAx] relation p d H x e w)
    (hi : Γ ⊢[PRAAx] lt i e) (hj : Γ ⊢[PRAAx] lt j e)
    (a : Γ ⊢[PRAAx] conjugate p d H x i ≐ conjugate p d H x j) :
    Γ ⊢[PRAAx] i ≐ j := by
  ipra_cases (lt_or_le i j) as [ij,ji] with [h,hi,hj,a]
  · exact .botE _ ((distinct h ij hj).impE a)
  ipra_cases (lt_or_le j i) as [ji',ij] with [h,hi,a,ji]
  · exact .botE _ ((distinct h ji' hi).impE a.eqSymm)
  · exact le_antisymm ij ji

#print axioms injective

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Minimal

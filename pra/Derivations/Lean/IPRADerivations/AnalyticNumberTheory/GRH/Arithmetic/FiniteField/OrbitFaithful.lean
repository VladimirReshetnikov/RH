import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitPrimitive

/-! At a primitive root evaluation detects every nonzero
residue. Linearity then separates any two distinct words
of degree below d. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H w x u v : PTm n}

theorem detected (h : Γ ⊢[PRAAx] realization p d H w x) (hu : Γ ⊢[PRAAx] member p d u) :
    Γ ⊢[PRAAx] neg (read p d H x u ≐ zero) := by
  have a := evaluate_power h (index p d w u)
  ipra_rw [(covers h hu).andE₂] at a using [subst_read]
  have b := (power_mem h.andE₁ h.andE₂.andE₂.andE₁.andE₁ (index p d w u)).andE₂
  exact .impI (b.wk.impE (a.wk.eqSymm.eqTrans .hyp0))

theorem read_add (h : Γ ⊢[PRAAx] valid p d H) (x u v : PTm n) :
    Γ ⊢[PRAAx] read p d H x (plus p d u v) ≐ plus p d (read p d H x u) (read p d H x v) :=
  add h x u v (fits d) (le_refl _)

theorem faithful (h : Γ ⊢[PRAAx] realization p d H w x)
    (hu : Γ ⊢[PRAAx] lt u (pw p d)) (hv : Γ ⊢[PRAAx] lt v (pw p d))
    (e : Γ ⊢[PRAAx] read p d H x u ≐ read p d H x v) : Γ ⊢[PRAAx] u ≐ v := by
  ipra_cases (eq_or_ne u v) as [eq,ne] with [h,hu,hv,e]
  · exact eq
  have f := h.andE₁
  refine .botE _ ((detected h (minus_mem f hu hv ne)).impE ?_)
  have t := read_add f x v (pneg p (width d) v)
  ipra_rw [padd_neg _ _ (pos f),read_const f x (pos f)] at t using [subst_read,subst_plus]
  exact (read_add f _ _ _).eqTrans ((congr_plus _ _ e (.eqRefl _)).eqTrans t.eqSymm)

#print axioms detected
#print axioms faithful

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

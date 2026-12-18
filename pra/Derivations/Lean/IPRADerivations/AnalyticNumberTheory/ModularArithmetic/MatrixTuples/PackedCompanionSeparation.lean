import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanionIntertwiner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomZero

/-! # Separating companion matrices by intertwiners

Suppose every nonzero first row gives a commuting unit for C.
Then any nonzero solution of B V = V C for another companion B
forces B = C. Indeed the unit for the first row of V is V itself. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d B C V z : PTm n} {S R : PTm 2}

theorem companion_eq_of_intertwiner (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (size p d d)) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (g : Γ ⊢[PRAAx] companion p d B) (h : Γ ⊢[PRAAx] rowChart S p d C z)
    (u : Γ ⊢[PRAAx] rightUnits S R p d z)
    (hv : Γ ⊢[PRAAx] lt V (size p d d))
    (e : Γ ⊢[PRAAx] mul p d d d B V ≐ mul p d d d V C)
    (ne : Γ ⊢[PRAAx] neg (V ≐ zero)) :
    Γ ⊢[PRAAx] B ≐ C := by
  have a := le_trans Common.one_le_two hp
  ipra_cases (lt_or_le zero (row p d d V zero)) as [nz,small] with [hp,hd,hb,hc,g,h,u,hv,e,ne,a]
  · have t := row_lt d d V zero a
    have b := rowChart_at h t
    have w := intertwiner_unique a g h.andE₁ hv b.andE₁ e b.andE₂.andE₁.eqSymm b.andE₂.andE₂.eqSymm
    have r := rightUnits_at u nz t
    have x := (mul_eq _ _ _ _ (.eqRefl B) w.eqSymm).eqTrans
      (e.eqTrans ((mul_eq _ _ _ _ w (.eqRefl _)).eqTrans b.andE₂.andE₁))
    exact (mul_restore hp r hb).eqSymm.eqTrans
      ((mul_eq _ _ _ _ x (.eqRefl _)).eqTrans (mul_restore hp r hc))
  exact .botE _ (ne.impE (intertwiner_unique a g g hv (zero_lt _ _ a) e (zero_intertwines _ _ _ _ a)
    ((le_antisymm small (zero_le _)).eqTrans (row_zero d a hd).eqSymm)))

theorem companion_eq_of_maps (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] lt B (size p d d)) (hc : Γ ⊢[PRAAx] lt C (size p d d))
    (g : Γ ⊢[PRAAx] companion p d B) (h : Γ ⊢[PRAAx] rowChart S p d C z)
    (u : Γ ⊢[PRAAx] rightUnits S R p d z)
    (ne : Γ ⊢[PRAAx] neg (homCount p d d B C ≐ one)) :
    Γ ⊢[PRAAx] B ≐ C := by
  ipra_cases (eq_or_ne B C) as [eq,no] with [hp,hd,hb,hc,g,h,u,ne]
  · exact eq
  refine .botE _ (ne.impE (trivial_of_zero (le_trans Common.one_le_two hp) ?_))
  ipra_enter [hv,e] with [hp,hd,hb,hc,g,h,u,no] using [subst_companion,subst_size,subst_mul,subst_rowChart,
    subst_rightUnits]
  ipra_scope i sh Δ
  ipra_cases (eq_or_ne i zero) as [eq,nonzero] with [hp,hd,hb,hc,g,h,u,no,hv,e]
  · exact eq
  exact .botE _ (no.impE (companion_eq_of_intertwiner hp hd hb hc g h u hv e nonzero))

#print axioms companion_eq_of_maps

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearRead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularProduct

/-! # Transport of the line radical by a basis fixing its distinguished vector -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t K J X Y i : PTm n}

def transportShear (p N t K J X : PTm n) :=
  readShear p N t (conjugate p N K J (shear p N t X))

ipra_subst transportShear [subst_readShear,subst_conjugate,subst_shear]

theorem shear_conjugate_first (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (b : Γ ⊢[PRAAx] basisChange p N K J)
    (h : Γ ⊢[PRAAx] fixesFirst p N K) :
    Γ ⊢[PRAAx] fixesFirst p N (conjugate p N K J (shear p N t X)) := by
  have a := first_inverse hp h b.andE₂.andE₂
  unfold fixesFirst
  ipra_enter [hi] with [hp,hn,h,a] using [subst_entry,subst_conjugate,subst_shear,subst_fixesFirst]
  exact (first_product _ hp a hi).eqTrans ((first_product _ hp (shear_first _ hp hn) hi).eqTrans
    (fixesFirst_at h hi))

theorem shear_conjugate_rows (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (b : Γ ⊢[PRAAx] basisChange p N K J)
    (h : Γ ⊢[PRAAx] fixesFirst p N K) :
    Γ ⊢[PRAAx] unchangedRows p N (conjugate p N K J (shear p N t X)) := by
  have u := le_trans Common.one_le_two hp
  have a := basisChange_reverse hp b
  unfold unchangedRows
  ipra_enter [hi,lo] with [hp,u,hn,h,a] using
    [subst_row,subst_conjugate,subst_shear,subst_fixesFirst,subst_mul,subst_unit]
  have z := (fixesFirst_at h hi).eqTrans (eqb_of_ne (Common.ne_of_lt lo))
  refine (row_mul _ _ _ _ u hi).eqTrans (Prf.eqTrans ?_ (row_eq _ _ _ _ a))
  exact (mul_eq _ _ _ _ (.eqRefl _) (shear_product_row _ hp hn hi z)).eqTrans (row_mul _ _ _ _ u hi).eqSymm

theorem transportShear_eq (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (b : Γ ⊢[PRAAx] basisChange p N K J)
    (h : Γ ⊢[PRAAx] fixesFirst p N K) :
    Γ ⊢[PRAAx] shear p N t (transportShear p N t K J X) ≐ conjugate p N K J (shear p N t X) :=
  shear_readShear hp hn (conjugate_lt _ _ _ _ (le_trans Common.one_le_two hp))
    (shear_conjugate_first _ hp hn b h) (shear_conjugate_rows _ hp hn b h)

theorem transportShear_injective (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ one+t) (b : Γ ⊢[PRAAx] basisChange p N K J)
    (h : Γ ⊢[PRAAx] fixesFirst p N K)
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) (hy : Γ ⊢[PRAAx] lt Y (size p one t))
    (e : Γ ⊢[PRAAx] transportShear p N t K J X ≐ transportShear p N t K J Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have u := le_trans Common.one_le_two hp
  refine shear_injective hp hn hx hy (conjugate_injective hp b (shear_lt _ u hn) (shear_lt _ u hn) ?_)
  exact (transportShear_eq _ hp hn b h).eqSymm.eqTrans
    ((triangular_eq _ _ _ _ (.eqRefl _) e (.eqRefl _)).eqTrans (transportShear_eq _ hp hn b h))

#print axioms transportShear_eq
#print axioms transportShear_injective

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

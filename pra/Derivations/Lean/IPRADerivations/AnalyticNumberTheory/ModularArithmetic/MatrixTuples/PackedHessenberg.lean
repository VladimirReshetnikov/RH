import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLowerPivot

/-! # Advancing a leading row through a lower Hessenberg matrix

The entries one step above the diagonal are one. All entries farther
above it vanish. No condition is placed on the last row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d K T i j a : PTm n}

def hessenbergColumn (p d T j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶
    entry (Syn.shift p) (Syn.shift d) (Syn.shift T) (var 0) (Syn.shift j) ≐
      eqb (Syn.shift j) (succ (var 0)))

def hessenberg (p d T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    hessenbergColumn (Syn.shift p) (Syn.shift d) (Syn.shift T) (var 0))

ipra_subst hessenbergColumn [Syn.shift_subst,Syn.subst_shift,subst_entry]
ipra_subst hessenberg [Syn.shift_subst,Syn.subst_shift,subst_hessenbergColumn]

theorem hessenberg_at (h : Γ ⊢[PRAAx] hessenberg p d T)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d T i j ≐ eqb j (succ i) := by
  have k : Γ ⊢[PRAAx] hessenbergColumn p d T j := by
    ipra_elim h at j with [hj] using [hessenberg,subst_hessenbergColumn]
  ipra_elim k at i with [ij] using [hessenbergColumn,subst_entry]

private theorem other_term (h : Γ ⊢[PRAAx] hessenberg p d T)
    (r : Γ ⊢[PRAAx] lowerPivot p d K i ≐ one)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j d)
    (ha : Γ ⊢[PRAAx] lt a d) (ne : Γ ⊢[PRAAx] neg (i ≐ a)) :
    Γ ⊢[PRAAx] entry p d K i a * entry p d T a j ≐ zero := by
  ipra_cases (lt_or_le a i) as [before,after] with [h,r,ij,hj,ha,ne]
  · have z : _ ⊢[PRAAx] lt (succ a) j := lt_of_le_of_lt before ij
    exact mul_eq_zero_of_right ((hessenberg_at h (le_of_lt z) hj).eqTrans
      (eqb_of_ne (.impI ((Common.ne_of_lt z).wk.impE Prf.hyp0.eqSymm))))
  exact mul_eq_zero_of_left ((lowerPivot_at r after ha).eqTrans
    (eqb_of_ne (.impI (ne.wk.impE Prf.hyp0.eqSymm))))

theorem hessenberg_step (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] hessenberg p d T)
    (r : Γ ⊢[PRAAx] lowerPivot p d K i ≐ one)
    (ij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d (mul p d d d K T) i j ≐ eqb j (succ i) := by
  have hi := lt_of_lt_of_le ij (le_of_lt hj)
  refine (mul_at _ _ _ hp hi hj).eqTrans (Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _))
    ((rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)).eqTrans (hessenberg_at h ij hj)))
  refine (sum_supported_at _ hi ?_).eqTrans ((factor_at _ _ _ _ _ _ _ _).eqTrans ?_)
  · ipra_enter [ha,ne] with [h,r,ij,hj] using [subst_args,subst_hessenberg,subst_lowerPivot]
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans (other_term h r ij hj ha ne)
  exact (congrMul ((lowerPivot_at r (le_refl _) hi).eqTrans (eqb_of_eq (.eqRefl _)))
    (.eqRefl _)).eqTrans (one_mul _)

#print axioms hessenberg_step

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

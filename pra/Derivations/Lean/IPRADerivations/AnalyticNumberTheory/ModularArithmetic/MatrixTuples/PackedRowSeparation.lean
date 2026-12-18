import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylov
import IPRADerivations.Foundations.BoundedReflection

/-! # Finding a row that separates two images

If D M vanishes and D V does not, a nonzero row of D V identifies
a row of D that annihilates M and detects V. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t l d A D M V : PTm n}

private def rowBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  row (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def nonzeroRow (p m d A : PTm n) := wit rowBody m (pairT (pairT p m) (pairT d A))

def separatingIndex (p m t d D V : PTm n) := nonzeroRow p m d (mul p m t d D V)

def separator (p m t d D V : PTm n) := row p m t D (separatingIndex p m t d D V)

ipra_subst nonzeroRow [wit,Search.mu,subst_ap2]
ipra_subst separatingIndex [subst_nonzeroRow,subst_mul]
ipra_subst separator [subst_row,subst_separatingIndex]

private theorem rowBody_at (p m d A i : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (pairT (pairT p m) (pairT d A)) ≐ row p m d A i := by
  ipra_eval [rowBody,subst_row]

theorem nonzeroRow_spec (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p m d))
    (ne : Γ ⊢[PRAAx] neg (A ≐ zero)) :
    Γ ⊢[PRAAx] lt (nonzeroRow p m d A) m ⋏ neg (row p m d A (nonzeroRow p m d A) ≐ zero) := by
  ipra_cases (ex_cases rowBody m (pairT (pairT p m) (pairT d A))) as [none,some] with [hp,ha,ne]
  · refine .botE _ (ne.impE (ext_rows hp ha (zero_lt _ _ hp) ?_))
    unfold agreeRows
    ipra_enter [hi] with [none,hp] using [subst_row,exB,allB,subst_ap2]
    exact (rowBody_at _ _ _ _ _).eqSymm.eqTrans ((ex_none _ none hi).eqTrans (row_zero _ hp hi).eqSymm)
  have a := ex_elim _ some
  exact .andI a.andE₁ (.impI (a.andE₂.wk.impE ((rowBody_at _ _ _ _ _).eqTrans .hyp0)))

theorem separator_spec (hp : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] mul p m t l D M ≐ zero)
    (hv : Γ ⊢[PRAAx] neg (mul p m t d D V ≐ zero)) :
    let u := separator p m t d D V
    Γ ⊢[PRAAx] lt u (pw p t) ⋏ (pullRow p t l M u ≐ zero) ⋏ neg (pullRow p t d V u ≐ zero) := by
  have a := nonzeroRow_spec hp (mul_lt _ _ _ _ _ hp) hv
  exact .andI (row_lt _ _ _ _ hp) (.andI
    ((row_mul _ _ _ _ hp a.andE₁).eqSymm.eqTrans
      ((row_eq _ _ _ _ hm).eqTrans (row_zero _ hp a.andE₁)))
    (.impI (a.andE₂.wk.impE ((row_mul _ _ _ _ hp.wk a.andE₁.wk).eqTrans .hyp0))))

#print axioms nonzeroRow_spec
#print axioms separator_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankel

/-! # Self-duality of invertible companion matrices -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d A C : PTm n}

theorem frameTest_transpose (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p d d))
    (g : Γ ⊢[PRAAx] frameTest p d d A ≐ one) :
    Γ ⊢[PRAAx] frameTest p d d (transpose p d d A) ≐ one := by
  have u := le_trans Common.one_le_two hp
  have r := reverse_inverse hp ha (frameInverse_spec g).andE₂
  exact frameTest_of (transpose_lt _ _ _ u) ((transpose_mul _ _ _ _ _ u).eqSymm.eqTrans
    ((transpose_eq _ _ _ r).eqTrans (transpose_unit _ hp)))

theorem transpose_one (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p one one)) :
    Γ ⊢[PRAAx] transpose p one one A ≐ A := by
  refine ext hp (transpose_lt _ _ _ hp) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_transpose,subst_entry]
  refine (transpose_at _ hp hi hj).eqTrans ?_
  ipra_rw [le_antisymm (Order.le_of_lt_succ hi) (zero_le _),
    le_antisymm (Order.le_of_lt_succ hj) (zero_le _)] using [subst_entry]

theorem hankel_basis (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (g : Γ ⊢[PRAAx] frameTest p d d A ≐ one)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) :
    let K := lineRows p d A
    let J := frameInverse p d d K
    Γ ⊢[PRAAx] basisChange p d K J ⋏ conjugate p d K J A ≐ transpose p d d A := by
  have u := le_trans Common.one_le_two hp
  have r := cyclicColumns_unit hp ha c
  have q := (basisChange_unit d hp).andE₂
  have h := frameTest_of q.andE₁ ((mul_eq _ _ _ _ (.eqRefl _) r).eqTrans q.andE₂)
  have b := (line_basis hp hd ha g h).andE₁
  refine .andI b ?_
  exact (mul_eq _ _ _ _ (hankel_intertwines u c (row_lt _ _ _ _ u)).eqSymm (.eqRefl _)).eqTrans
    (mul_restore hp (basisChange_reverse hp b) (transpose_lt _ _ _ u))

theorem companion_self_dual (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] lt C (size p d d)) (g : Γ ⊢[PRAAx] frameTest p d d C ≐ one)
    (c : Γ ⊢[PRAAx] companion p d C) :
    let A := transpose p d d C
    let K := lineRows p d A
    let J := frameInverse p d d K
    Γ ⊢[PRAAx] basisChange p d K J ⋏ conjugate p d K J A ≐ C := by
  have u := le_trans Common.one_le_two hp
  have v : Γ ⊢[PRAAx] companion p d (transpose p d d (transpose p d d C)) := by
    ipra_rw [transpose_transpose u hc] using [subst_companion]
    exact c
  have b := hankel_basis hp hd (transpose_lt _ _ _ u) (frameTest_transpose hp hc g) v
  exact .andI b.andE₁ (b.andE₂.eqTrans (transpose_transpose u hc))

#print axioms frameTest_transpose
#print axioms transpose_one
#print axioms hankel_basis
#print axioms companion_self_dual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

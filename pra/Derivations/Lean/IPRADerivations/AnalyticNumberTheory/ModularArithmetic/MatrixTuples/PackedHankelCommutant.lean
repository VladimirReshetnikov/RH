import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHankelBasis

/-! # A simultaneous pairing for the commutant of a companion

If the transpose of A is a companion, every Krylov matrix K of A
is symmetric. For any B commuting with A, the product KB is another
such Krylov matrix, so KB = BᵀK. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d A B v : PTm n}

theorem hankel_commutant (hp : Γ ⊢[PRAAx] le one p)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) (hv : Γ ⊢[PRAAx] lt v (pw p d))
    (e : Γ ⊢[PRAAx] mul p d d d A B ≐ mul p d d d B A) :
    let K := krylov p d d A v
    Γ ⊢[PRAAx] mul p d d d K B ≐ mul p d d d (transpose p d d B) K := by
  have r := krylov_mul d hp hv e
  exact r.eqTrans ((hankel_symmetric hp c (pullRow_lt _ _ _ _ hp)).eqSymm.eqTrans
    ((transpose_eq _ _ _ r.eqSymm).eqTrans ((transpose_mul _ _ _ _ _ hp).eqTrans
      (mul_eq _ _ _ _ (.eqRefl _) (hankel_symmetric hp c hv)))))

theorem fixesFirst_linear (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] d ≐ one)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (h : Γ ⊢[PRAAx] fixesFirst p d A) :
    Γ ⊢[PRAAx] A ≐ unit p d := by
  have u := le_trans Common.one_le_two hp
  refine ext u ha (unit_lt _ u) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hd,h] using [subst_entry,subst_unit,subst_fixesFirst]
  have z := le_antisymm (Order.le_of_lt_succ (lt_congr (.eqRefl _) hd hj)) (zero_le _)
  refine Prf.eqTrans ?_ (unit_at hp hi hj).eqSymm
  ipra_rw [z] using [subst_entry,subst_eqb]
  exact fixesFirst_at h hi

/-- In dimension one this works even for the zero operator. -/
theorem lineRows_linear (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] d ≐ one)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) :
    Γ ⊢[PRAAx] lineRows p d A ≐ unit p d := by
  have u := le_trans Common.one_le_two hp
  have a := le_congr (.eqRefl _) hd.eqSymm (le_refl one)
  have e := fixesFirst_linear hp hd (cyclicColumns_lt _ _ u) (cyclicColumns_first A hp a)
  have q := (basisChange_unit d hp).andE₂
  have f := frameTest_of q.andE₁ ((mul_eq _ _ _ _ (.eqRefl _) e).eqTrans q.andE₂)
  exact fixesFirst_linear hp hd (krylov_lt _ _ _ _ u) (lineRows_first hp a ha f)

#print axioms hankel_commutant
#print axioms fixesFirst_linear
#print axioms lineRows_linear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovBackward
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearCompanion

/-! # A companion basis fixing a cyclic first vector -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A J v : PTm n}

def dualRow (p N A : PTm n) :=
  row p N N (frameInverse p N N (cyclicColumns p N A)) zero

def lineRows (p N A : PTm n) := krylov p N N A (dualRow p N A)

ipra_subst dualRow [subst_row,subst_frameInverse,subst_cyclicColumns]
ipra_subst lineRows [subst_krylov,subst_dualRow]

theorem lineRows_first (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (h : Γ ⊢[PRAAx] frameTest p N N (cyclicColumns p N A) ≐ one) :
    Γ ⊢[PRAAx] fixesFirst p N (lineRows p N A) := by
  have u := le_trans Common.one_le_two hp
  have r := (frameInverse_spec h).andE₂
  refine krylov_fixesFirst hp hn ha (row_lt _ _ _ _ u) ?_
  refine (row_mul _ _ _ _ u hn).eqSymm.eqTrans ((row_eq _ _ _ _ r).eqTrans ?_)
  unfold row
  ipra_rw [transpose_unit _ hp] using [subst_column]

theorem lineRows_frame (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (h : Γ ⊢[PRAAx] frameTest p N N (cyclicColumns p N A) ≐ one) :
    Γ ⊢[PRAAx] frameTest p N N (lineRows p N A) ≐ one := by
  have u := le_trans Common.one_le_two hp
  have a := frameInverse_spec g
  exact krylov_frame_of_first hp a.andE₁ (row_lt _ _ _ _ u) (reverse_inverse hp ha a.andE₂)
    (lineRows_first hp hn ha h)

theorem krylov_companion (hp : Γ ⊢[PRAAx] le two p)
    (hv : Γ ⊢[PRAAx] lt v (pw p N)) (a : Γ ⊢[PRAAx] mul p N N N (krylov p N N A v) J ≐ unit p N) :
    Γ ⊢[PRAAx] companion p N (conjugate p N (krylov p N N A v) J A) := by
  have u := le_trans Common.one_le_two hp
  unfold companion shiftRow
  ipra_enter [hi,hj] with [hp,u,hv,a] using [subst_entry,subst_mul,subst_unit,subst_conjugate,subst_krylov]
  refine (same_row_entry u (le_of_lt hi) hi hj ?_).eqTrans ((unit_at hp hi hj).eqTrans
    (Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm)))
  exact (row_mul _ _ _ _ u (le_of_lt hi)).eqTrans ((mul_eq _ _ _ _ (.eqRefl _)
    (krylov_step _ u hv hi).eqSymm).eqTrans ((row_mul _ _ _ _ u hi).eqSymm.eqTrans (row_eq _ _ _ _ a)))

/-- For an invertible operator, the first column being cyclic provides
a conjugation to row companion form fixing the first coordinate vector. -/
theorem line_basis (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (g : Γ ⊢[PRAAx] frameTest p N N A ≐ one)
    (h : Γ ⊢[PRAAx] frameTest p N N (cyclicColumns p N A) ≐ one) :
    let K := lineRows p N A
    Γ ⊢[PRAAx] cyclicLineBasis p N A K (frameInverse p N N K) := by
  have u := le_trans Common.one_le_two hp
  have a := frameInverse_spec (lineRows_frame hp hn ha g h)
  have b : Γ ⊢[PRAAx] lt (lineRows p N A) (size p N N) := krylov_lt _ _ _ _ u
  exact .andI (.andI b a) (.andI (lineRows_first hp hn ha h)
    (krylov_companion hp (row_lt _ _ _ _ u) (reverse_inverse hp b a.andE₂)))

#print axioms line_basis

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

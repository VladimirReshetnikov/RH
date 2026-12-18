import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovForward

/-! # A backward Krylov family certifies independence of normalized rows -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH.SpreadSingular (eqb_offset)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B v i j K V : PTm n}

theorem paired_backward_diagonal (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] lt B (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] mul p N N N A B ≐ unit p N)
    (f : Γ ⊢[PRAAx] fixesFirst p N (krylov p N N A v))
    (hi : Γ ⊢[PRAAx] lt (i+j) N) :
    Γ ⊢[PRAAx] entry p N (paired p N A B v) (i+j) i ≐ eqb j zero := by
  ipra_induct_upto i using [subst_entry,subst_paired]
  · have a := lt_of_le_of_lt (le_add_left _ _) hi
    ipra_rw [IPRA.zero_add] using [subst_entry]
    exact (first_cyclic _ _ hp a).eqTrans ((fixesFirst_at f a).eqTrans
      (Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm)))
  ipra_step [ih,hk] with [hp,hb,hv,e,f,hi] using
    [subst_entry,subst_paired,subst_mul,subst_unit,subst_size,subst_fixesFirst,subst_krylov]
  have a := lt_of_le_of_lt hk (lt_of_le_of_lt (le_add_right _ _) hi)
  have b := lt_congr (succ_add _ _) (.eqRefl _) (lt_of_le_of_lt (add_le_add_right _ hk) hi)
  ipra_rw [succ_add] using [subst_entry]
  exact (paired_backward hp hb hv e b a).eqTrans ih

theorem paired_backward_lower (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] lt B (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] mul p N N N A B ≐ unit p N)
    (f : Γ ⊢[PRAAx] fixesFirst p N (krylov p N N A v)) :
    Γ ⊢[PRAAx] unitLower p N (transpose p N N (paired p N A B v)) := by
  unfold unitLower lowerColumn
  ipra_enter [hj,hij] with [hp,hb,hv,e,f] using [subst_entry,subst_paired,subst_mul,
    subst_unit,subst_size,subst_fixesFirst,subst_krylov,subst_transpose]
  have r := eq_add_of_le hij
  refine (transpose_at _ (le_trans Common.one_le_two hp) (lt_of_le_of_lt hij hj) hj).eqTrans ?_
  ipra_rw [r] using [subst_entry]
  exact (paired_backward_diagonal hp hb hv e f (lt_congr r (.eqRefl _) hj)).eqTrans
    ((eqb_offset _ _ _).eqSymm.eqTrans (Common.congrEqb (.eqRefl _) (IPRA.add_zero _)))

theorem frame_of_product_transpose (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] frameTest p N N (transpose p N N (mul p N N N K V)) ≐ one) :
    Γ ⊢[PRAAx] frameTest p N N K ≐ one := by
  have u := le_trans Common.one_le_two hp
  have a := (frameInverse_spec h).andE₂
  have r := (transpose_mul _ _ _ _ _ u).eqSymm.eqTrans
    ((transpose_eq _ _ _ a).eqTrans (transpose_unit _ hp))
  have y := (mul_eq _ _ _ _ (transpose_transpose u (mul_lt _ _ _ _ _ u)).eqSymm (.eqRefl _)).eqTrans r
  have b := (mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans y
  exact frameTest_of (mul_lt _ _ _ _ _ u) (reverse_inverse hp (mul_lt _ _ _ _ _ u) b)

theorem krylov_frame_of_first (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] lt B (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] mul p N N N A B ≐ unit p N)
    (f : Γ ⊢[PRAAx] fixesFirst p N (krylov p N N A v)) :
    Γ ⊢[PRAAx] frameTest p N N (krylov p N N A v) ≐ one :=
  frame_of_product_transpose hp (unitLower_frame (le_trans Common.one_le_two hp)
    (paired_backward_lower hp hb hv e f))

#print axioms paired_backward_lower
#print axioms krylov_frame_of_first

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

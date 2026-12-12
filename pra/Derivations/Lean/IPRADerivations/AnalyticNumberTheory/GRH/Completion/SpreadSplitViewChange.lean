import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitViewProduct

/-! Read intertwining and composition in the Krylov predicates
from identities between products of the stored matrix words. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (composes intertwines rowEq subst_composes subst_intertwines subst_rowEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

theorem view_intertwines (U X Y : PTm 3) (a b : Bool) (p r k s l z t u x y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hu : Γ ⊢[PRAAx] view U a b p r k l t u)
    (hx : Γ ⊢[PRAAx] view X b b p r k l z x)
    (hy : Γ ⊢[PRAAx] view Y a a p r k l t y)
    (e : Γ ⊢[PRAAx] product p (dimension r k) s u x ≐ product p (dimension r k) s y u) :
    Γ ⊢[PRAAx] intertwines U X Y p (dimension r k) z t := by
  unfold intertwines rowEq
  ipra_enter [hi,hj] with [hp,hl,hu,hx,hy,e] using [subst_dimension,subst_dot,subst_product,subst_view]
  have left := view_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hl hu hx hi hj
  have right := view_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hl hy hu hi hj
  ipra_rw [e] at left using [subst_cell]
  exact left.eqTrans right.eqSymm

theorem view_composes (R U : PTm 3) (p r k s l z t u v w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hl : Γ ⊢[PRAAx] lt l s)
    (hr : Γ ⊢[PRAAx] view R true true p r k l t w)
    (hu : Γ ⊢[PRAAx] view U true false p r k l t u)
    (hv : Γ ⊢[PRAAx] view U true false p r k l z v)
    (e : Γ ⊢[PRAAx] product p (dimension r k) s w v ≐ u) :
    Γ ⊢[PRAAx] composes R U p (dimension r k) z t := by
  unfold composes
  ipra_enter [hi,hj] with [hp,hl,hr,hu,hv,e] using [subst_dimension,subst_dot,subst_product,subst_view,subst_inst3]
  have left := view_at _ _ _ _ _ _ _ _ _ _ _ hu hi hj
  have right := view_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hl hr hv hi hj
  ipra_rw [e] at right using [subst_cell]
  exact (congrAp2 remF left (.eqRefl _)).eqTrans
    ((Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂.eqTrans right.eqSymm)

#print axioms view_intertwines
#print axioms view_composes

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

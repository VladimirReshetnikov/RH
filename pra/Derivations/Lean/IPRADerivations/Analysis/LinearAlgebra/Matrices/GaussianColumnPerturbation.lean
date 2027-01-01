import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramVariation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianColumnError

/-! # Perturbing both factors of a matrix-vector product

The entry bound R applies only to the original matrix and vector.
The new matrix entries have bound R + 1 since their displacement is
at most one. Each product therefore contributes at most (2R + 1)/Q
to the error in its row. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameArithmetic (product_distance)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_den
  distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open TerminalRowGramVariation (entriesBounded subst_entriesBounded entry_bound_at
  entriesClose subst_entriesClose entry_close_at rowClose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C Y X b N i R Q D : PTm n}

theorem close_half_triangle {j k l : PTm n} (h : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] close A B N j k one (two*D))
    (b : Γ ⊢[PRAAx] close B C N k l one (two*D)) :
    Γ ⊢[PRAAx] close A C N j l one D := by
  have h2 := Common.one_le_mul _ _ (le_succ_self one) h
  unfold close
  ipra_enter [hi] with [h,h2,a,b] using [subst_close,subst_distanceBounded,subst_cell,two,one]
  refine distance_radius_mono _ _ _ _ _ _ h2 h ?_
    (distance_triangle_same _ _ _ _ _ _ h2 (close_at a hi) (close_at b hi))
  exact le_of_eq_add (d := zero) (by ipra_ring)

theorem perturb_at (hi : Γ ⊢[PRAAx] lt i b) (hq : Γ ⊢[PRAAx] le one Q)
    (hy : Γ ⊢[PRAAx] entriesBounded Y b N R) (ha : Γ ⊢[PRAAx] entriesBounded A N one R)
    (dy : Γ ⊢[PRAAx] entriesClose Y X b N one Q) (da : Γ ⊢[PRAAx] close A B N zero zero one Q) :
    Γ ⊢[PRAAx] distanceBounded (cell (rightMap Y A b N one) i zero)
      (cell (rightMap X B b N one) i zero) (N*(R+succ R)) Q := by
  refine distance_congr (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist (R+succ R) Q [hj] with [hi,hq,hy,ha,dy,da] using
    [scalarDot,subst_scalarData,subst_entriesBounded,subst_entriesClose,subst_close,one]
  have e := entry_close_at _ _ _ _ _ _ _ _ dy hi hj
  have x := norm_from_distance_same (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one) (distance_radius_mono_den (le_refl one) hq e))
    (entry_bound_at _ _ _ _ _ _ hy hi hj)
  refine distance_congr (scalar_body_at _ _ _ _ _).eqSymm (scalar_body_at _ _ _ _ _).eqSymm
    ?_ (.eqRefl _) (product_distance _ _ _ _ _ _ _ _ _ hq e (close_at da hj)
      (entry_bound_at _ _ _ _ _ _ ha hj (le_refl one)) x)
  ipra_ring

/-- The extra unit makes the precision positive also for an empty inner sum. -/
def perturbPrecision (N R D : PTm n) := succ (N*(R+succ R))*D

ipra_subst perturbPrecision

theorem perturbPrecision_pos (N R : PTm n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (perturbPrecision N R D) :=
  Common.one_le_mul _ _ (Common.one_le_succ _) hd

theorem perturb_close (hd : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] entriesBounded Y b N R) (ha : Γ ⊢[PRAAx] entriesBounded A N one R)
    (dy : Γ ⊢[PRAAx] entriesClose Y X b N one (perturbPrecision N R D))
    (da : Γ ⊢[PRAAx] close A B N zero zero one (perturbPrecision N R D)) :
    Γ ⊢[PRAAx] close (rightMap Y A b N one) (rightMap X B b N one) b zero zero one D := by
  have hq := perturbPrecision_pos N R hd
  have budget : Γ ⊢[PRAAx] le (N*(R+succ R)*D) (one*perturbPrecision N R D) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (mul_le_mul_right D (le_succ_self _))
  unfold close
  ipra_enter [hi] with [hd,hq,hy,ha,dy,da,budget] using [subst_entriesBounded,subst_entriesClose,
    subst_close,subst_perturbPrecision,subst_rightMap,subst_distanceBounded,subst_cell,one]
  exact distance_radius_mono _ _ _ _ _ _ hq hd budget (perturb_at hi hq hy ha dy da)

/-- Compare an entire rectangle one column at a time. -/
def columnsClose (Y X b N C Q : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  close (Syn.shift Y) (Syn.shift X) (Syn.shift b) (var 0) (var 0) (Syn.shift C) (Syn.shift Q))

ipra_subst columnsClose [Syn.shift_subst,Syn.subst_shift,subst_close]

theorem entriesClose_of_columns (dy : Γ ⊢[PRAAx] columnsClose Y X b N C Q) :
    Γ ⊢[PRAAx] entriesClose Y X b N C Q := by
  unfold entriesClose rowClose
  ipra_enter [hi,hj] with [dy] using [subst_columnsClose,subst_distanceBounded,subst_cell]
  ipra_specialize dy at (var 0) as e with [hj] using [columnsClose,subst_close]
  exact close_at e hi

theorem perturb_of_columns (hd : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] entriesBounded Y b N R) (ha : Γ ⊢[PRAAx] entriesBounded A N one R)
    (dy : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ close (Syn.shift Y) (Syn.shift X)
      (Syn.shift b) (var 0) (var 0) one (Syn.shift (perturbPrecision N R D))))
    (da : Γ ⊢[PRAAx] close A B N zero zero one (perturbPrecision N R D)) :
    Γ ⊢[PRAAx] close (rightMap Y A b N one) (rightMap X B b N one) b zero zero one D := by
  refine perturb_close hd hy ha (entriesClose_of_columns ?_) da
  simpa only [columnsClose,Syn.shift,one,PTm.subst_zero,PTm.subst_succ] using dy

#print axioms close_half_triangle
#print axioms perturb_at
#print axioms subst_perturbPrecision
#print axioms perturbPrecision_pos
#print axioms perturb_close
#print axioms subst_columnsClose
#print axioms entriesClose_of_columns
#print axioms perturb_of_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftResidual

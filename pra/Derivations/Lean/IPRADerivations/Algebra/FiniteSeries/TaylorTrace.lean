import IPRADerivations.Algebra.FiniteSeries.TaylorMoments

/-! # Sum Taylor evaluations by descending their power sums

Each base term b(j) need only lift to the sum of the j-th powers.
The individual inputs of the Taylor evaluations may lie outside
the base algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem taylor_cell_row (u f : PTm 2) (q F R S N k x H h : PTm n) :
    Γ ⊢[PRAAx] taylorAt u q F R S N k (inst2 f h x) H ≐
      jetSum (taylorCell u f) q F N k (pairT h (taylorData q F R S N x H)) := by
  refine jet_sum_congr (taylorBody u) _ _ _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_taylorData,subst_inst2]
  exact (taylor_body_at _ _ _ _ _ _ _ _ _).eqTrans (taylor_cell_at _ _ _ _ _ _ _ _ _ _ _).eqSymm

theorem taylor_cell_column (u f : PTm 2) (q F R S N m x H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    let z := taylorData q F R S N x H
    Γ ⊢[PRAAx] jetAct q F R S N (inst2 u j H) (jetSum (powerCell f) q F N m (pairT j z)) ≐
      jetSum (transposeBody (taylorCell u f)) q F N m (pairT j z) := by
  intro z
  unfold z
  refine jet_sum_act _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hh] using [subst_taylorData,subst_inst2]
  refine Prf.eqTrans ?_ (transpose_at _ _ _ _).eqSymm
  exact (jet_act_congr _ _ _ _ _ (.eqRefl _) (power_cell_at _ _ _ _ _ _ _ _ _ _)).eqTrans
    (taylor_cell_at _ _ _ _ _ _ _ _ _ _ _).eqSymm

theorem taylor_trace (g u v b f a : PTm 2) (q D B T p F R S y N m k U V z x w : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom g q D B T p F R S y)
    (coeff : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      inst2 g (inst2 u (var 0) (Syn.shift U)) (Syn.shift y) ≐ inst2 v (var 0) (Syn.shift V)))
    (powers : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      jetMap g (Syn.shift N) (Syn.shift y) (inst2 b (var 0) (Syn.shift z)) ≐
        jetSum (powerCell f) (Syn.shift p) (Syn.shift F) (Syn.shift N) (Syn.shift m)
          (pairT (var 0) (taylorData (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
            (Syn.shift N) (Syn.shift x) (Syn.shift V)))))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 a (var 0) (Syn.shift w) ≐
        taylorAt v (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
          (Syn.shift k) (inst2 f (var 0) (Syn.shift x)) (Syn.shift V))) :
    Γ ⊢[PRAAx] jetMap g N y (momentSum u b q D B T N k z U) ≐ jetSum a p F N m w := by
  have eq : Γ ⊢[PRAAx] jetSum a p F N m w ≐
      nestedSum (taylorCell v f) p F N m k (taylorData p F R S N x V) := by
    refine nested_sum_of_rows a (taylorCell v f) p F N m k w (taylorData p F R S N x V) ?_
    ipra_enter [hh] using [subst_taylorData]
    exact (rows.allOpen.wk.impE hh).eqTrans (taylor_cell_row _ _ _ _ _ _ _ _ _ _ _)
  refine Prf.eqTrans ?_ (eq.eqTrans (nested_transpose _ _ _ _ _ _ _ hp)).eqSymm
  refine jet_map_sum g (momentBody u b) (nestedBody (transposeBody (taylorCell v f)))
    q D B T p F R S y N k (taylorData q D B T N z U)
    (nestedData p F N m (taylorData p F R S N x V)) hom ?_
  ipra_enter [hj] with [hp,hom] using [subst_coeffHom,subst_taylorData,subst_nestedData]
  ipra_scope j sh Δ shifting [p,F,R,S,N,m,x,V,q,D,B,T,z,U]
  refine (jet_map_congr g _ _ (moment_body_at u b q' D' B' T' N' z' U' j)).eqTrans ?_
  refine (jet_map_act g _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine Prf.eqTrans ?_ (nested_at _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (taylor_cell_column v f p' F' R' S' N' m' x' V' j hp)
  exact jet_act_congr _ _ _ _ _ (coeff.allOpen.wk.impE hj) (powers.allOpen.wk.impE hj)

#print axioms taylor_cell_row
#print axioms taylor_cell_column
#print axioms taylor_trace

end LeanProofs.IPRA.Algebra.FiniteSeries

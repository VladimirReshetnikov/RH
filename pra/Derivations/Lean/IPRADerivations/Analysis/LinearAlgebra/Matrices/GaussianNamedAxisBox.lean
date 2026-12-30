import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedAxisAction

/-! # Escape from a box after applying a matrix along an axis

A small output would be small on every line. The inverse of each
phase matrix then bounds its input line at any chosen precision.
Reassembling those lines would contradict the input escape. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedAxisBox

open_ipra

open LeanProofs.IPRA.Combinatorics
open AxisIndex (flat flat_lt)
open GaussianNamedAxisAction (nameF address data subst_data line lineData line_at
  line_regular lineInputs subst_lineInputs output_at)
open GaussianNamedEnergy (inside inside_at subst_inside)
open GaussianNamedFiniteProductFamily (regularRows subst_regularRows)
open GaussianNamedInverseBox (next subst_next)
open GaussianNamedMatrixFamily (valid subst_valid cost subst_cost at_phase)
open GaussianRationalMetric (subst_bounded)
open GaussianEnergyShell (vector escapes escapes_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inside_line (F : PR 2) (A N K b m a j x y p r B : PTm n)
    (ha : Γ ⊢[PRAAx] lt a A) (hj : Γ ⊢[PRAAx] lt j b)
    (box : Γ ⊢[PRAAx] inside F address (A*K*b) (data N K b m x y) p r B) :
    Γ ⊢[PRAAx] inside F GaussianNamedMatrixAction.address K (lineInputs N b m a j x y) p r B := by
  ipra_enter [hi] with [ha,hj,box] using [subst_inside,subst_data,subst_lineInputs,subst_bounded]
  ipra_scope i sh Δ shifting [A,N,K,b,m,a,j,x,y]
  ipra_rw [(output_at N' K' b' m' a' i j' x' y' hi hj).eqSymm] using [subst_bounded,subst_ap2]
  exact inside_at _ _ _ _ _ _ _ _ box (flat_lt A' K' b' a' i j' ha hi hj)

theorem collect (f : PR 2) (t : PTm 2) (A N b x p r B k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (A*N*b))
    (h : Γ ⊢[PRAAx] inside f (line t) N
      (lineData N b (AxisIndex.outer N b k) (rem k b) x) p r B) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (ap2 f p (inst2 t k x)) r B := by
  ipra_rcases AxisIndex.split A N b k hk as ⟨_,hi,_,eqn⟩
  have e := (line_at (Γ := Γ) t N b (AxisIndex.outer N b k) (AxisIndex.middle N b k)
    (rem k b) x).eqTrans (congrInst2 t eqn (.eqRefl x))
  ipra_rw [e.eqSymm] using [subst_ap2,subst_bounded]
  exact inside_at _ _ _ _ _ _ _ _ h hi

def factor (h : PR 2) (v : PTm 2) (m K N z B : PTm n) :=
  next B (cost h v m K N z)

ipra_subst factor [subst_next,subst_cost]

theorem backwards (f g h : PR 2) (t u v : PTm 2) (A N K b m x y z p r B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ok : Γ ⊢[PRAAx] valid g h u v m K N y z)
    (hf : Γ ⊢[PRAAx] regularRows f t (A*N*b) x) (hb : Γ ⊢[PRAAx] le one B)
    (hr : Γ ⊢[PRAAx] le (two*(two*factor h v m K N z B)) r)
    (box : Γ ⊢[PRAAx] inside (nameF f g t u) address (A*K*b) (data N K b m x y)
      zero r (two*factor h v m K N z B)) :
    Γ ⊢[PRAAx] inside f t (A*N*b) x p r (two*B) := by
  ipra_enter [hk] with [hm,ok,hf,hb,hr,box] using [subst_regularRows,subst_valid,subst_inside,
    subst_data,subst_factor,subst_bounded]
  ipra_scope k sh Δ shifting [A,N,K,b,m,x,y,z,p,r,B]
  ipra_rcases AxisIndex.split A' N' b' k hk as ⟨ha,_,hj,_⟩
  have hp := (div_mod_at (x := rem k b') (Common.pos_of_one_le hm)).andE₂
  ipra_rcases at_phase g h u v m' K' N' y' z' _ ok hp as ⟨hg,hh,inv,cap⟩
  have row := line_regular f t A' N' b' _ _ x' hf ha hj
  have small := inside_line _ A' N' K' b' m' _ _ x' y' _ _ _ ha hj box
  exact collect f t A' N' b' x' p' r' _ k hk
    (GaussianNamedInverseBox.backwards _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ row hg hh inv cap hb hr small)

theorem transport (f g h : PR 2) (t u v : PTm 2) (A N K b m x y z r B base : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ok : Γ ⊢[PRAAx] valid g h u v m K N y z)
    (hb : Γ ⊢[PRAAx] le one B)
    (cut : Γ ⊢[PRAAx] le (two*(two*factor h v m K N z B)) (fstT base))
    (src : Γ ⊢[PRAAx] vector f t (A*N*b) x r base (two*B)) :
    Γ ⊢[PRAAx] vector (nameF f g t u) address (A*K*b) (data N K b m x y)
      r base (two*factor h v m K N z B) := by
  have hf := src.andE₁
  refine .andI (GaussianNamedAxisAction.regular _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm ok hf) (.impI ?_)
  ipra_branch late with [hm,ok,hf,hb]
  have hr := le_trans cut.wk late
  have hx := src.andE₂.wk.impE late
  refine escapes_at _ _ _ _ _ _ zero (.impI ?_)
  ipra_branch box with [hm,ok,hf,hb,hr,hx]
  unfold escapes at hx
  ipra_rcases hx as out with [hm,ok,hf,hb,hr,box] using [subst_valid,subst_regularRows,
    subst_inside,subst_data,subst_factor]
  exact out.impE (backwards f g h t u v _ _ _ _ _ _ _ _ (var 0) _ _ hm ok hf hb hr box)

#print axioms inside_line
#print axioms collect
#print axioms backwards
#print axioms transport

end LeanProofs.IPRA.Analysis.GaussianNamedAxisBox

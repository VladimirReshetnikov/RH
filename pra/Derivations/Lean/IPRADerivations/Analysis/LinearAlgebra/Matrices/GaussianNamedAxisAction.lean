import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedMatrixFamily
import IPRADerivations.Combinatorics.AxisIndex

/-! # Matrix actions along one axis of a flat array of names

Treat a vector of length A·N·b as an array with indices (a,i,j).
For each fixed (a,j), multiply the N entries along the middle axis
by the K-by-N matrix at phase j modulo m. The output has length A·K·b.
All indices and dimensions are arithmetic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedAxisAction

open_ipra

open LeanProofs.IPRA.Combinatorics
open AxisIndex (flat middle outer subst_flat subst_middle subst_outer flat_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianEuclideanDistanceName (pointCN subst_pointCN)
open GaussianNamedFiniteProductFamily (regularRows regular_at subst_regularRows)
open GaussianNamedMatrixAction (inputs subst_inputs)
open GaussianNamedMatrixFamily (valid subst_valid at_phase)
open NameTactics (pointCN_data_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lineData (N b a j x : PTm n) := pairT (pairT N b) (pairT (pairT a j) x)
def line (t : PTm 2) : PTm 2 :=
  let dims := fstT (var 1)
  let idx := fstT (sndT (var 1))
  inst2 t (flat (fstT dims) (sndT dims) (fstT idx) (var 0) (sndT idx)) (sndT (sndT (var 1)))

def lineInputs (N b m a j x y : PTm n) :=
  inputs N (lineData N b a j x) (entry y (rem j m))

def nameF (f g : PR 2) (t u : PTm 2) :=
  GaussianNamedLinearForm.nameF f g (line t) u

def data (N K b m x y : PTm n) :=
  pairT (pairT (pairT N K) (pairT b m)) (pairT x y)

def cell (N K b m x y k : PTm n) :=
  inst2 GaussianNamedMatrixAction.address (middle K b k)
    (lineInputs N b m (outer K b k) (rem k b) x y)

def address : PTm 2 :=
  let dims := fstT (var 1)
  let sizes := fstT dims
  let strides := sndT dims
  let p := sndT (var 1)
  cell (fstT sizes) (sndT sizes) (fstT strides) (sndT strides) (fstT p) (sndT p) (var 0)

ipra_subst lineData
ipra_subst lineInputs [subst_inputs,subst_lineData,subst_entry,rem,subst_ap2]
ipra_subst data
ipra_subst cell [subst_middle,subst_outer,subst_lineInputs,subst_inst2,rem,subst_ap2]

theorem line_at (t : PTm 2) (N b a i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (line t) i (lineData N b a j x) ≐ inst2 t (flat N b a i j) x := by
  ipra_eval! [line,lineData,subst_flat,subst_inst2]

theorem address_at (N K b m x y k : PTm n) :
    Γ ⊢[PRAAx] inst2 address k (data N K b m x y) ≐ cell N K b m x y k := by
  let dims := pairT (pairT N K) (pairT b m)
  have d := fst_pair (Γ := Γ) dims (pairT x y)
  have s := (congrFst d).eqTrans (fst_pair (pairT N K) (pairT b m))
  have t := (congrSnd d).eqTrans (snd_pair (pairT N K) (pairT b m))
  have p := snd_pair (Γ := Γ) dims (pairT x y)
  change Γ ⊢[PRAAx] Syn.subst ![k,data N K b m x y] address ≐ _
  simp only [address,subst_cell,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst s).eqTrans (fst_pair N K),(congrSnd s).eqTrans (snd_pair N K),
      (congrFst t).eqTrans (fst_pair b m),(congrSnd t).eqTrans (snd_pair b m),
      (congrFst p).eqTrans (fst_pair x y),(congrSnd p).eqTrans (snd_pair x y),Prf.eqRefl k]
    using [subst_cell,data]

theorem output_at (N K b m a i j x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] inst2 address (flat K b a i j) (data N K b m x y) ≐
      inst2 GaussianNamedMatrixAction.address i (lineInputs N b m a j x y) := by
  have h := AxisIndex.read K b a i j hi hj
  refine (address_at N K b m x y _).eqTrans ?_
  unfold cell
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂] using [subst_inst2,subst_lineInputs]

theorem line_regular (f : PR 2) (t : PTm 2) (A N b a j x : PTm n)
    (hf : Γ ⊢[PRAAx] regularRows f t (A*N*b) x)
    (ha : Γ ⊢[PRAAx] lt a A) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] regularRows f (line t) N (lineData N b a j x) := by
  ipra_enter [hi] with [hf,ha,hj] using [subst_regularRows,subst_lineData]
  ipra_scope i sh Δ shifting [A,N,b,a,j,x]
  exact pointCN_data_congr (line_at t N' b' a' i j' x').eqSymm
    (regular_at _ _ _ _ _ hf (flat_lt A' N' b' a' i j' ha hi hj))

theorem regular (f g h : PR 2) (t u v : PTm 2) (A N K b m x y z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ok : Γ ⊢[PRAAx] valid g h u v m K N y z)
    (hf : Γ ⊢[PRAAx] regularRows f t (A*N*b) x) :
    Γ ⊢[PRAAx] regularRows (nameF f g t u) address (A*K*b) (data N K b m x y) := by
  ipra_enter [hk] with [hf,hm,ok] using [subst_regularRows,subst_valid,subst_data]
  ipra_scope k sh Δ shifting [A,N,K,b,m,x,y,z]
  ipra_rcases AxisIndex.split A' K' b' k hk as ⟨ha,hi,hj,_⟩
  have reg := line_regular f t A' N' b' _ _ x' hf ha hj
  have hp := (div_mod_at (x := rem k b') (Common.pos_of_one_le hm)).andE₂
  have hg := (at_phase g h u v m' K' N' y' z' _ ok hp).andE₁
  have rows := GaussianNamedMatrixAction.regular f g (line t) u N' K' _ _ reg hg
  exact pointCN_data_congr (address_at N' K' b' m' x' y' k).eqSymm
    (regular_at _ _ _ _ _ rows hi)

#print axioms line_at
#print axioms address_at
#print axioms output_at
#print axioms line_regular
#print axioms regular

end LeanProofs.IPRA.Analysis.GaussianNamedAxisAction

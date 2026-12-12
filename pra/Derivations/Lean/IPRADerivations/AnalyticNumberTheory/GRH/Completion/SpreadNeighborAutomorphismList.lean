import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIsometryList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborShellProgram

/-! The automorphism order and the actual symmetry program of
an ambient class. Each rank is measured with the same parameters
as the finite shell list. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAutomorphismList

open_ipra
open SpreadNeighborIsometryList (size subst_size element subst_element selected unique coverage)
open SpreadNeighborIsometrySearch (witness)
open SpreadNeighborInverseBound (normalize)
open SpreadNeighborGroup (occurs)
open SpreadNeighborShellProgram (Parameters parameters subst_parameters)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborUniqueness (uniqueAt)
open SpreadNeighborCancellation (subst_equal)
open SpreadNeighborLattice (isometry)
open SpreadNeighborFiniteGroup (Frames metric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def order (P : Parameters) (T : PTm 2) (dim : PTm 1) : PTm 2 :=
  let x := var 1
  let t := pairT (var 0) x
  size T (inst1 P.forms x) (inst1 dim x) (inst1 P.limit x) t t

def symmetry (P : Parameters) (T : PTm 2) (dim : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  let t := var 1
  element T (inst1 P.forms x) (inst1 dim x) (inst1 P.limit x) t t (var 0)

def install (B : Tables) (P : Parameters) : Tables :=
  let F := SpreadNeighborShellProgram.install B P
  {F with
    atlas := {F.atlas with ambientOrder := order P B.forms B.size}
    matrices := {F.matrices with symmetry := symmetry P B.forms B.size}}

variable {P : Parameters} {F : Frames} {T : PTm 2} {dim : PTm 1} {M N C L x t i X Y : PTm n}

theorem order_at (T : PTm 2) (t : PTm n) (a : Γ ⊢[PRAAx] parameters P dim M N C x) :
    Γ ⊢[PRAAx] inst2 (order P T dim) t x ≐ size T M N C (pairT t x) (pairT t x) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,x] (order P T dim) ≐ _
  simp only [order,subst_inst1,subst_size,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [a.andE₁,a.andE₂.andE₁,a.andE₂.andE₂] using [subst_size]

theorem symmetry_at (T : PTm 2) (t i : PTm n) (a : Γ ⊢[PRAAx] parameters P dim M N C x) :
    Γ ⊢[PRAAx] inst2 (symmetry P T dim) i (pairT t x) ≐
      element T M N C (pairT t x) (pairT t x) i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT t x] (symmetry P T dim) ≐ _
  simp only [symmetry,subst_inst1,subst_element,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair] using [subst_element,subst_inst1]
  ipra_rw [a.andE₁,a.andE₂.andE₁,a.andE₂.andE₂] using [subst_element]

theorem distinct (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hi : Γ ⊢[PRAAx] lt i (inst2 (order P T dim) t x)) :
    Γ ⊢[PRAAx] uniqueAt (symmetry P T dim) N N (inst2 (order P T dim) t x) (pairT t x) i := by
  ipra_enter [hj,e] with [a,hi] using [subst_parameters,subst_equal]
  have l := lt_congr (.eqRefl _) (order_at _ _ a) hj
  have r := lt_congr (.eqRefl _) (order_at _ _ a) hi
  ipra_rw [symmetry_at _ _ _ a,symmetry_at _ _ _ a] at e using [subst_equal]
  exact unique l r e

theorem automorphism (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hi : Γ ⊢[PRAAx] lt i (inst2 (order P T dim) t x)) :
    let y := pairT t x
    let Q := inst2 (symmetry P T dim) i y
    Γ ⊢[PRAAx] isometry T M N y y Q (witness T M N C y y Q) := by
  intro y Q
  ipra_rw [symmetry_at T t i a] using [Q,y,SpreadNeighborLattice.subst_isometry,
    SpreadNeighborIsometrySearch.subst_witness]
  exact (selected (lt_congr (.eqRefl _) (order_at _ _ a) hi)).andE₂

theorem represented (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hm : Γ ⊢[PRAAx] lt zero M) (g : Γ ⊢[PRAAx] metric F T L N C t x)
    (h : Γ ⊢[PRAAx] isometry T M N (pairT t x) (pairT t x) X Y) :
    Γ ⊢[PRAAx] occurs (symmetry P T dim) (inst2 (order P T dim) t x) (pairT t x) (normalize Y X N) := by
  let r := SpreadNeighborIsometryList.position T M N C (pairT t x) (pairT t x) (normalize Y X N)
  have w := coverage hm g g h
  refine .exI r ?_
  simp [Syn.inst_zero,Syn.subst_inst_shift]
  exact .andI (lt_congr (.eqRefl _) (order_at _ _ a).eqSymm w.andE₁)
    ((symmetry_at _ _ r a).eqTrans w.andE₂)

#print axioms distinct
#print axioms automorphism
#print axioms represented

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAutomorphismList

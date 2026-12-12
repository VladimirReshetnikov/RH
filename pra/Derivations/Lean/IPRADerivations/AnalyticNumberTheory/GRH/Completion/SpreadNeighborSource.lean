import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborPadding

/-! Replicate each complement class over its reverse labels.
Its weight and automorphism order are independent of the label.
Extend every computed automorphism to the target of the split chart
by acting trivially on the distinguished summand. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSource

open_ipra
open SpreadNeighborShellProgram (Parameters parameters)
open SpreadNeighborAutomorphismList (order symmetry distinct)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborPadding (pad subst_pad recover)
open SpreadNeighborCancellation (subst_equal)
open SpreadNeighborUniqueness (uniqueAt identify)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Source where
  parameters : Parameters
  forms : PTm 2
  size : PTm 1
  amount : PTm 2
  degree : PTm 1
  payload : PTm 1

def dimension (S : Source) (x : PTm n) := inst1 S.size (inst1 S.payload x)
def original (S : Source) (j x : PTm n) := quo j (inst1 S.degree x)
def copy (S : Source) (F : PTm 2) : PTm 2 :=
  inst2 F (original S (var 0) (var 1)) (inst1 S.payload (var 1))
def count (S : Source) := copy S (order S.parameters S.forms S.size)
def member (S : Source) (j x i : PTm n) :=
  inst2 (symmetry S.parameters S.forms S.size) i (pairT (original S j x) (inst1 S.payload x))
def oriented (S : Source) (dim : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  pad (member S (fstT (var 1)) x (var 0)) (dimension S x) (inst1 dim x)

def install (B : Tables) (S : Source) : Tables :=
  { B with
    atlas := {B.atlas with source := copy S S.amount, sourceOrder := count S}
    matrices := {B.matrices with oriented := oriented S B.size}}

ipra_subst dimension [subst_inst1]
ipra_subst original [subst_inst1]
ipra_subst member [subst_original,subst_inst1]

theorem copy_at (S : Source) (F : PTm 2) (j x : PTm n) :
    inst2 (copy S F) j x = inst2 F (original S j x) (inst1 S.payload x) := by
  change Syn.subst ![j,x] (copy S F) = _
  simp only [copy,subst_inst2,subst_original,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem read (S : Source) (dim : PTm 1) (j x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (oriented S dim) i (pairT j x) ≐
      pad (member S j x i) (dimension S x) (inst1 dim x) := by
  ipra_eval [oriented,subst_pad,subst_member,subst_dimension,subst_inst1]

variable {S : Source} {dim : PTm 1} {x j i N : PTm n}

theorem current (S : Source) (x : PTm n) :
    Γ ⊢[PRAAx] parameters S.parameters S.size (inst1 S.parameters.forms (inst1 S.payload x))
      (dimension S x) (inst1 S.parameters.limit (inst1 S.payload x)) (inst1 S.payload x) :=
  .andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))

theorem unique (hN : Γ ⊢[PRAAx] inst1 dim x ≐ N) (h : Γ ⊢[PRAAx] le (dimension S x) N)
    (hi : Γ ⊢[PRAAx] lt i (inst2 (count S) j x)) :
    Γ ⊢[PRAAx] uniqueAt (oriented S dim) N N (inst2 (count S) j x) (pairT j x) i := by
  unfold count at hi ⊢
  rw [copy_at] at hi ⊢
  have u := distinct (current S x) hi
  ipra_enter [hk,e] with [hN,h,u] using [SpreadNeighborUniqueness.subst_uniqueAt,subst_original,subst_dimension,subst_equal]
  ipra_rw* [read,hN] at e using [subst_pad,subst_equal]
  exact identify u hk (recover h e)

#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSource

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborShellList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFiniteAtlas

/-! Install the square-shell list as the actual mark and vector
programs of an atlas. The count is indexed by (class, parameters).
Vector selection uses (index, (class, parameters)). -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellProgram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open SpreadNeighborSquareShell (trace shell)
open SpreadNeighborShellList (size subst_size vector subst_vector position selected coverage unique)
open SpreadNeighborColumn (canonical)
open SpreadNeighborCancellation (equal subst_equal)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborGramFrame (frame)
open SpreadNeighborUniqueness (uniqueAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Parameters where
  forms : PTm 1
  limit : PTm 1
  targets : PTm 2

def marks (P : Parameters) (T : PTm 2) (dim : PTm 1) : PTm 2 :=
  let x := var 1
  size T P.targets (inst1 P.forms x) (inst1 dim x) (inst1 P.limit x) (pairT (var 0) x)

def vectors (P : Parameters) (T : PTm 2) (dim : PTm 1) : PTm 2 :=
  let x := sndT (var 1)
  vector T P.targets (inst1 P.forms x) (inst1 dim x) (inst1 P.limit x) (var 1) (var 0)

def install (B : Tables) (P : Parameters) : Tables :=
  {B with
    atlas := {B.atlas with marks := marks P B.forms B.size}
    matrices := {B.matrices with vector := vectors P B.forms B.size}}

def parameters (P : Parameters) (dim : PTm 1) (M N C x : PTm n) :=
  (inst1 P.forms x ≐ M) ⋏ (inst1 dim x ≐ N) ⋏ (inst1 P.limit x ≐ C)

ipra_subst parameters [subst_inst1]

variable {P : Parameters} {T : PTm 2} {dim : PTm 1} {M N C t x i X H U L : PTm n}

theorem marks_at (T : PTm 2) (t : PTm n) (a : Γ ⊢[PRAAx] parameters P dim M N C x) :
    Γ ⊢[PRAAx] inst2 (marks P T dim) t x ≐ size T P.targets M N C (pairT t x) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,x] (marks P T dim) ≐ _
  simp only [marks,subst_inst1,subst_size,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [a.andE₁,a.andE₂.andE₁,a.andE₂.andE₂] using [subst_size]

theorem vector_at (T : PTm 2) (t i : PTm n) (a : Γ ⊢[PRAAx] parameters P dim M N C x) :
    Γ ⊢[PRAAx] inst2 (vectors P T dim) i (pairT t x) ≐ vector T P.targets M N C (pairT t x) i := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT t x] (vectors P T dim) ≐ _
  simp only [vectors,subst_inst1,subst_vector,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [snd_pair] using [subst_vector,subst_inst1]
  ipra_rw [a.andE₁,a.andE₂.andE₁,a.andE₂.andE₂] using [subst_vector]

theorem listed (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hi : Γ ⊢[PRAAx] lt i (inst2 (marks P T dim) t x)) :
    Γ ⊢[PRAAx] uniqueAt (vectors P T dim) N one (inst2 (marks P T dim) t x) (pairT t x) i := by
  ipra_enter [hj,e] with [a,hi] using [subst_parameters,subst_equal]
  have l := lt_congr (.eqRefl _) (marks_at _ _ a) hj
  have r := lt_congr (.eqRefl _) (marks_at _ _ a) hi
  ipra_rw [vector_at _ _ _ a,vector_at _ _ _ a] at e using [subst_equal]
  exact unique l r e

theorem returned (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hi : Γ ⊢[PRAAx] lt i (inst2 (marks P T dim) t x)) :
    Γ ⊢[PRAAx] shell T P.targets M N (inst2 (vectors P T dim) i (pairT t x)) (pairT t x) := by
  ipra_rw [vector_at _ _ _ a] using [SpreadNeighborSquareShell.subst_shell]
  exact (selected (lt_congr (.eqRefl _) (marks_at _ _ a) hi)).andE₂

theorem covered (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hm : Γ ⊢[PRAAx] lt zero M) (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] frame (trace T zero (pairT t x)) H U L N C)
    (price : Γ ⊢[PRAAx] positive (qsub (naturalPoint C) (inst2 P.targets zero (pairT t x))))
    (h : Γ ⊢[PRAAx] shell T P.targets M N X (pairT t x)) :
    let r := position T P.targets M N X (pairT t x)
    Γ ⊢[PRAAx] lt r (inst2 (marks P T dim) t x) ⋏
      inst2 (vectors P T dim) r (pairT t x) ≐ canonical X N := by
  intro r
  have c := coverage hm hn f price h
  exact .andI (lt_congr (.eqRefl _) (marks_at _ _ a).eqSymm c.andE₁)
    ((vector_at _ _ _ a).eqTrans c.andE₂)

#print axioms listed
#print axioms returned
#print axioms covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborShellProgram

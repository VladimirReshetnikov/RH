import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMovingPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceEntryRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentFill

/-! # Compute both sides of a trace comparison from the filtered term programs -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)
open MomentParameters (fill readField shared)

structure TraceProgram (n : ℕ) where
  E : PTm n
  a : PTm n
  C : PTm n
  g : PTm n
  U : PTm n
  left : Side n
  right : Side n
  form : PTm n
  blocks : PTm n
  width : PTm n

namespace TraceProgram

variable {n : ℕ}

/-- Preserve the integral term and minor for the trace estimates.
Only the final output row uses the normalized pair of numbers. -/
def select (x : Side 2) (c : Cut 2) (K i : PTm 2) : Side 2 :=
  {x with cut := {x.cut with
    rank := readField K i c.rank
    index := readField K i c.index}}

def clearing (p : TraceProgram n) := p.left.cut.index*p.left.cut.weight

def source (p : TraceProgram 2) (c : Cut 2) (K : PTm 2) : TraceProgram 2 :=
  {p with left := select p.left c K (row K), right := select p.right c K (col K)}

def read (p : TraceProgram 2) (w u : PTm n) : TraceProgram n :=
  ⟨inst2 p.E w u, inst2 p.a w u, inst2 p.C w u, inst2 p.g w u, inst2 p.U w u,
    p.left.read w u, p.right.read w u,
    inst2 p.form w u, inst2 p.blocks w u, inst2 p.width w u⟩

def moving (p : TraceProgram n) (U N h : PTm n) :=
  TracePair.moving p.E p.a p.C U N p.g h

def normalized (p : TraceProgram n) (r : PairRow n) :=
  (p.moving p.U r.N (two*r.f)).row p.left p.right p.form p.blocks p.width r.M r.N p.clearing r.f r.k
    r.x.cut.term r.x.cut.minor r.y.cut.term r.y.cut.minor

def raw (p : TraceProgram 2) (c : Cut 2) (K : PTm 2) : PairRow 2 :=
  let q := p.source c K
  (q.moving q.U (sndT (sndT shared)) (two*sndT (fstT shared))).row q.left q.right
    q.form q.blocks q.width (fstT (sndT shared))
    (sndT (sndT shared)) q.clearing (sndT (fstT shared)) (fstT (fstT shared))
    (readField K (row K) c.term) (readField K (row K) c.minor)
    (readField K (col K) c.term) (readField K (col K) c.minor)

theorem fill_raw (p : TraceProgram 2) (c : Cut 2) (K : PTm 2) :
    fill c K (p.raw c K) = p.raw c K := rfl

theorem read_raw (p : TraceProgram 2) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let q := (p.source c K).read w u
    let r := (p.raw c K).read w u
    r = q.normalized r := by
  unfold raw
  dsimp only
  rw [TracePair.read_row]
  simp only [clearing, inst2, PTm.subst_mul]
  simp only [moving, TracePair.moving, TracePair.read, read, inst2,
    PTm.subst_add, one, PTm.subst_succ, PTm.subst_zero]
  rfl

#print axioms fill_raw
#print axioms read_raw

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants

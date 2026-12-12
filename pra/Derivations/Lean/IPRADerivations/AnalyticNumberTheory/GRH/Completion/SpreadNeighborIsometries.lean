import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAtlasBound

/-! Matrix readback for oriented marked isometries. Work in
rational bases of the underlying lattices. The forward matrix
takes the marked vector to a distinguished column and on the
fixed complement coordinates reads the chosen orientation. The
relative transformation of charts d and e is inverse(e)·map(d).
Agreement of these transformations recovers both data by ordinary
matrix cancellation, even if the two chart codes are different. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometries

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMatrixTrace (same subst_same chain flip)
open SpreadNeighborCancellation (equal subst_equal cancel)
open SpreadNeighborAtlas
open SpreadNeighborRelative (relative subst_relative sameMark)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Matrices where
  map : PTm 2
  inverse : PTm 2
  vector : PTm 2
  distinguished : PTm 2
  reference : PTm 2
  oriented : PTm 2
  symmetry : PTm 2

def vector (U : Matrices) (d x : PTm n) := inst2 U.vector (mark d) (pairT (owner d) x)

def base (U : Matrices) (d x : PTm n) := inst2 U.reference (mark d) (pairT (owner d) x)

def chart (U : Matrices) (A : Atlas) (N d x : PTm n) :=
  let F := inst2 U.map d x
  let G := inst2 U.inverse d x
  let j := label A d x
  identityCells (rightMap G F N N N) N ⋏ identityCells (rightMap F G N N N) N ⋏
    same (rightMap F (vector U d x) N N one) (inst2 U.distinguished j x) N one ⋏
    same (rightMap F (base U d x) N N N) (inst2 U.oriented (orientation d) (pairT j x)) N N

def identified (U : Matrices) (A : Atlas) (N d e x : PTm n) :=
  same (rightMap (inst2 U.inverse e x) (inst2 U.map d x) N N N)
    (inst2 U.symmetry (relative A d e x) (pairT (owner e) x)) N N

ipra_subst vector [subst_owner,subst_mark]
ipra_subst base [subst_owner,subst_mark]
ipra_subst chart [subst_label,subst_vector,subst_base,subst_orientation,subst_identityCells,
  subst_rightMap,subst_same]
ipra_subst identified [subst_relative,subst_owner,subst_rightMap,subst_same]

theorem equality (U : Matrices) (A : Atlas) (N d e c x : PTm n)
    (fixed : Γ ⊢[PRAAx] chart U A N e x)
    (h : Γ ⊢[PRAAx] identified U A N d e x) (g : Γ ⊢[PRAAx] identified U A N c e x)
    (sameIndex : Γ ⊢[PRAAx] relative A c e x ≐ relative A d e x) :
    Γ ⊢[PRAAx] equal (inst2 U.map d x) (inst2 U.map c x) N N := by
  unfold identified at g
  ipra_rw [sameIndex] at g using [subst_same]
  exact cancel fixed.andE₂.andE₁ (chain h (flip g))

theorem vector_eq (U : Matrices) (A : Atlas) (N d c x : PTm n)
    (h : Γ ⊢[PRAAx] chart U A N d x) (g : Γ ⊢[PRAAx] chart U A N c x)
    (j : Γ ⊢[PRAAx] label A c x ≐ label A d x)
    (maps : Γ ⊢[PRAAx] equal (inst2 U.map d x) (inst2 U.map c x) N N) :
    Γ ⊢[PRAAx] equal (vector U d x) (vector U c x) N one := by
  have s := g.andE₂.andE₂.andE₁
  ipra_rw [j] at s using [subst_same]
  exact SpreadNeighborCancellation.mark h.andE₁ maps (chain h.andE₂.andE₂.andE₁ (flip s))

theorem equal_of_same {A B M N : PTm n} (e : Γ ⊢[PRAAx] same A B M N) :
    Γ ⊢[PRAAx] equal A B M N := by
  unfold equal
  ipra_enter [hi] with [e] using [subst_same]
  unfold SpreadNeighborCancellation.row
  ipra_enter [hj] with [hi,e] using [subst_same]
  exact GaussianTranslatedNonconstant.recode_congr (SpreadMatrixTrace.read e hi hj)

theorem orientation_eq (U : Matrices) (A : Atlas) (N d c x : PTm n)
    (h : Γ ⊢[PRAAx] chart U A N d x) (g : Γ ⊢[PRAAx] chart U A N c x)
    (j : Γ ⊢[PRAAx] label A c x ≐ label A d x) (t : Γ ⊢[PRAAx] owner c ≐ owner d)
    (p : Γ ⊢[PRAAx] mark c ≐ mark d)
    (maps : Γ ⊢[PRAAx] equal (inst2 U.map d x) (inst2 U.map c x) N N) :
    let y := pairT (label A d x) x
    Γ ⊢[PRAAx] equal (inst2 U.oriented (orientation c) y) (inst2 U.oriented (orientation d) y) N N := by
  intro y
  have s := g.andE₂.andE₂.andE₂
  unfold base at s
  ipra_rw [t,p,j] at s using [subst_same,subst_rightMap]
  have e := chain (flip s) (chain (flip (SpreadNeighborCancellation.after (base U d x) N maps))
    h.andE₂.andE₂.andE₂)
  exact equal_of_same e

#print axioms equality
#print axioms vector_eq
#print axioms orientation_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIsometries

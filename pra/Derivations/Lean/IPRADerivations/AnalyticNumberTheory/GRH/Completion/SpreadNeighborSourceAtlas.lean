import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratorAtlas
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGeneratorClosure
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceLift

/-! Install the source lifts on oriented atlas entries. The source
matrices S, Q, E depend only on the upper class and rank. The target
trace agreement depends only on the complement class. The first of
the stored trace forms is the ordinary trace. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadOrthogonalProjector (adjoint)
open SpreadNeighborAtlas (owner subst_owner)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices chart)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIntegralBasis (coordinate shape)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborPartMatrix (parts signed_rows)
open SpreadNeighborLattice (preserves)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceProducts (agrees)
open SpreadNeighborLocalMembership (basis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure SourceMatrices where
  gram : PTm 2
  left : PTm 2
  error : PTm 2

def sourceTests (T : Tables) (W : Matrices) (C : SourceMatrices) (p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (owner d) y
  let X := inst2 W.map d y
  let G := inst2 W.inverse d y
  let S := inst2 C.gram (owner d) y
  let Q := inst2 C.left (owner d) y
  let E := inst2 C.error (owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    SpreadNeighborRowTests.scaled G N (p*p) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) S (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    integral Q N ⋏ integral E N ⋏
    SpreadNeighborBezout.unit (rightMap (adjoint Q N N) S N N N) E (p*p) N

def sourceLift (M : PTm 1) (X Q : PTm 2) : PTm 2 :=
  let N := inst1 M (var 1)
  rightMap (inst2 X (var 0) (var 1)) (inst2 Q (owner (var 0)) (var 1)) N N N

theorem source_lift_read (M : PTm 1) (X Q : PTm 2) (d y : PTm n) :
    let N := inst1 M y
    inst2 (sourceLift M X Q) d y = rightMap (inst2 X d y) (inst2 Q (owner d) y) N N N := by
  ipra_eval [sourceLift,subst_rightMap,subst_owner,subst_inst1,subst_inst2]

theorem lines_of_source (H : SpreadNeighborBasisChange.Basis) (split : PTm 1)
    (T : Tables) (W : Matrices) (C : SourceMatrices) (i x f L N d : PTm n)
    (hc : T.change = basis H split)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x))) (hl : Γ ⊢[PRAAx] lt zero L) :
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    let u := pairT (inst2 T.complement d y) y
    let X := inst2 W.map d y
    let G := inst2 W.inverse d y
    let Q := inst2 C.left (owner d) y
    (Γ ⊢[PRAAx] shape T.basis N (p*p) u) →
    inst2 T.lifts d y = rightMap X Q N N N →
    (Γ ⊢[PRAAx] inst2 T.parts d y ≐ parts G N (p*p)) →
    (Γ ⊢[PRAAx] chart W T.atlas N d y) →
    (Γ ⊢[PRAAx] preserves T.forms L N (pairT zero (pairT (owner d) y)) (pairT one u) X) →
    (Γ ⊢[PRAAx] sourceTests T W C p i f N d y) →
    (Γ ⊢[PRAAx] lineTests T W p i f N d y) := by
  intro p y u X G Q hb e r c a h
  ipra_obtain ⟨hx,cols,dg,s,g,q,m,b⟩ := h
  have rr := SpreadNeighborGeneratorClosure.both hp hb hx q cols
  have hq := SpreadNeighborIntegralProduct.matrix hx q
  have trace : Γ ⊢[PRAAx] SpreadMatrixTrace.same
      (SpreadNeighborTraceForm.pull (inst2 T.forms zero (pairT one u)) X N)
      (inst2 T.forms zero (pairT zero (pairT (owner d) y))) N N := by
    ipra_elim a at zero with [hl] using [SpreadMatrixTrace.subst_same,SpreadNeighborTraceForm.subst_pull]
  have hd := le_trans Common.one_le_two (SpreadNeighborNormalize.two_square hp.andE₁)
  have v := SpreadNeighborSourceLift.lifted_tests hd hb g hx
    (SpreadNeighborRepresentative.chart_inverse c).andE₂ trace s q m b dg
  unfold lineTests lineMatrix
  rw [e,hc]
  rw [hc] at cols rr
  refine .andI (forward_matrix H split _ _ i x d u f N X hp hx cols)
    (.andI (forward_matrix H split _ _ i x d u f N _ hp hq rr) ?_)
  ipra_rw [r] using [SpreadNeighborFiniteChart.subst_rows]
  exact signed_rows hd v

#print axioms lines_of_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSourceDescent

/-! Install the integral trace dual at the actual class and rank.
The discriminant depends only on the base datum. The computation
reads the same prime as the local changes of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 175000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (subst_rightMap)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadNeighborAtlas (owner)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceScale (scaled)
open SpreadNeighborTraceProducts (agrees)
open SpreadNeighborDiscriminantDual (dual left error subst_left subst_error at_prime)
open SpreadNeighborBezout (subst_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceData (M split Δ : PTm 1) (S A : PTm 2) : SourceMatrices :=
  let p := inst1 split (inst1 previous (var 1))
  let c := inst1 Δ (sndT (var 1))
  let N := inst1 M (var 1)
  ⟨S, left (inst2 A (var 0) (var 1)) c (p*p) N, error c (p*p) N⟩

theorem left_at (M split Δ : PTm 1) (S A : PTm 2) (j i x : PTm n) :
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] inst2 (traceData M split Δ S A).left j y ≐
      left (inst2 A j y) (inst1 Δ x) (p*p) (inst1 M y) := by
  intro p y
  change Γ ⊢[PRAAx] Syn.subst ![j,y] (traceData M split Δ S A).left ≐ _
  simp only [traceData,y,p,subst_left,subst_inst1,subst_inst2,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [previous_at,snd_pair] using [subst_inst1,subst_left]

theorem error_at (M split Δ : PTm 1) (S A : PTm 2) (j i x : PTm n) :
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    Γ ⊢[PRAAx] inst2 (traceData M split Δ S A).error j y ≐
      error (inst1 Δ x) (p*p) (inst1 M y) := by
  intro p y
  change Γ ⊢[PRAAx] Syn.subst ![j,y] (traceData M split Δ S A).error ≐ _
  simp only [traceData,y,p,subst_error,subst_inst1,subst_sndT,PTm.subst_mul,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw* [previous_at,snd_pair] using [subst_inst1,subst_error]

def traceTests (T : Tables) (W : Matrices) (S A : PTm 2) (Δ p i f N d y : PTm n) :=
  let u := pairT (inst2 T.complement d y) y
  let t := pairT (owner d) y
  let X := inst2 W.map d y
  let G := inst2 W.inverse d y
  let s := inst2 S (owner d) y
  integral X N ⋏
    onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
      p i f N (pairT d y) u X ⋏
    SpreadNeighborRowTests.scaled G N (p*p) ⋏
    scaled (inst2 T.forms zero (pairT zero t)) s (signed (p*p) zero) N ⋏
    agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u ⋏
    dual (inst2 A (owner d) y) s Δ N

theorem change_terms {Q E Q' E' S D N : PTm n} (l : Γ ⊢[PRAAx] Q' ≐ Q) (r : Γ ⊢[PRAAx] E' ≐ E)
    (h : Γ ⊢[PRAAx] integral Q N ⋏ integral E N ⋏
      SpreadNeighborBezout.unit (GaussianRationalRightMapRank.rightMap
        (SpreadOrthogonalProjector.adjoint Q N N) S N N N) E D N) :
    Γ ⊢[PRAAx] integral Q' N ⋏ integral E' N ⋏
      SpreadNeighborBezout.unit (GaussianRationalRightMapRank.rightMap
        (SpreadOrthogonalProjector.adjoint Q' N N) S N N N) E' D N := by
  ipra_rw* [l,r] using [subst_integral,subst_unit,subst_rightMap,subst_adjoint]
  exact h

theorem tests_of_dual (T : Tables) (W : Matrices) (M split Δ : PTm 1)
    (S A : PTm 2) (d i f x : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime (inst1 split (pairT i x)))
    (good : Γ ⊢[PRAAx] neg (rem (inst1 Δ x) (inst1 split (pairT i x)) ≐ zero)) :
    let p := inst1 split (pairT i x)
    let y := pairT (succ i) x
    (Γ ⊢[PRAAx] traceTests T W S A (inst1 Δ x) p i f (inst1 M y) d y) →
    (Γ ⊢[PRAAx] sourceTests T W (traceData M split Δ S A) p i f (inst1 M y) d y) := by
  intro p y h
  ipra_obtain ⟨a,b,c,u,v,g⟩ := h
  refine .andI a (.andI b (.andI c (.andI u (.andI v ?_))))
  exact change_terms (left_at M split Δ S A (owner d) i x)
    (error_at M split Δ S A (owner d) i x) (at_prime hp good g)

#print axioms tests_of_dual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

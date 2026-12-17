import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCutSearch
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFlagSupport

/-! # A short standard prefix is disjoint from the entire moving frame

The Gram comparison forces the moving coefficients to vanish
wherever their leading standard coefficient vanishes. Shorten the
moving list to the cut, where the search proved joint independence. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalStarAlgebraTraceForm (traceForm subst_traceForm basisTraceGram_symmetric)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalTailSystem (supported supportedAt subst_supportedAt subst_occurs subst_comparisons
  shorten_all zero_of_independent)

namespace RationalIntegralPlane

ipra_subst lattice [subst_ambient,PTm.subst_monus,one]
ipra_subst flagComparisons [subst_comparisons,subst_matMul,subst_inclusions]

variable {n : ℕ} {Γ : List (Fm PTm n)} {g s j u h A N T P X : PTm n}

theorem flag_supported (m : PTm n)
    (pos : Γ ⊢[PRAAx] le one g) (hn : Γ ⊢[PRAAx] le one N)
    (dim : Γ ⊢[PRAAx] u ≐ g+one+(s+s))
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h)
    (small : Γ ⊢[PRAAx] le j s)
    (tests : Γ ⊢[PRAAx] flagComparisons X (g*h) (u*h) s h) :
    let d := u*h
    let F := inclusions (g*h) h (s*h)
    let G := matMul X F d d (s*h+h)
    let J := traceForm T (lattice N g s h) u h
    let Y := matMul (positiveAction A N g s h) X d d d
    (Γ ⊢[PRAAx] matEq (metricGram J Y d d) J d d) →
    (Γ ⊢[PRAAx] supported G F d (j*h) h (succ (monus s j)) m) := by
  dsimp only [supported]
  intro iso
  ipra_enter [hi] with [pos,hn,dim,st,pt,norm,small,tests,iso] using
    [subst_supportedAt,subst_inclusions,subst_matMul,subst_symmetric,subst_positivePivots,
     subst_matEq,subst_metricGram,subst_scaleMat,subst_natCode,subst_flagComparisons,
     subst_positiveAction,subst_traceForm,subst_lattice,one]
  ipra_scope i sh Δ shifting [s,j,h]
  have fit : Δ ⊢[PRAAx] le (j'+i) s' :=
    le_congr (.eqRefl _) (eq_add_of_le small).eqSymm (add_le_add_left j' (Order.le_of_lt_succ hi))
  have width : Δ ⊢[PRAAx] j'*h'+i*h' ≐ (j'+i)*h' := by ipra_ring
  ipra_rw [width] using [subst_supportedAt]
  dsimp only [Δ] at fit
  unfold supportedAt
  ipra_enter [pair] with [pos,hn,dim,st,pt,norm,fit,tests,iso] using
    [subst_zeroMat,subst_occurs,subst_inclusions,subst_matMul,subst_symmetric,subst_positivePivots,
     subst_matEq,subst_metricGram,subst_scaleMat,subst_natCode,subst_flagComparisons,
     subst_positiveAction,subst_traceForm,subst_lattice,one]
  exact (occurrence_zero_iff pos hn dim st pt norm rfl fit tests iso pair).iffMpr (matEq_refl _ _ _)

#print axioms flag_supported

end RationalIntegralPlane

namespace PairedDiscriminants.TraceProgram

open RationalIntegralPlane

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i U V m : PTm n}

theorem CellSource.disjoint_at_cut (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let w := z.blocks*h+h
    let j := x.rank*h
    let F := inclusions (p.g*h) h (z.blocks*h)
    let G := matMul X F d d w
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] matEq (matMul G U d w m) (matMul F V d j m) d m) →
    (Γ ⊢[PRAAx] matEq V (zeroMat j m) j m) := by
  intro h d w j F G rank tests eq
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have iso := a.iso
  rw [a.metric,a.motion] at iso
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have rows := flag_supported m a.pos a.hn dim st a.field.andE₂.andE₂.andE₂.andE₂
    a.sim.andE₂ small tests iso
  have width : Γ ⊢[PRAAx] j+succ (monus z.blocks x.rank)*h ≐ w := by
    have total := congrMul (eq_add_of_le small).eqSymm (Prf.eqRefl h)
    unfold j w
    exact Prf.eqTrans (by ipra_ring) (congrAdd total (.eqRefl h))
  have shorter : Γ ⊢[PRAAx] matEq (matMul G U d j m) (matMul F V d j m) d m := by
    apply shorten_all rows
    ipra_rw [width] using [subst_matEq,subst_matMul]
    exact eq
  exact (zero_of_independent (cut_independent rank) shorter).andE₂

#print axioms CellSource.disjoint_at_cut

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis

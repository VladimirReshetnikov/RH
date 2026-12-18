import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianFilledScans
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentTraceList

/-! # Generate both sets of diagrams with a common mark bound

The reference width is the maximum of the four computed ranges
of retained marks. Each of the four decoder arguments is obtained
from the same filter as its trace diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 31500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open GaussianMatrixEnergy (KeyedTerms)
open RationalMatrixAlgebra (identityMat)

structure TraceLists (n : ℕ) where
  realDiagonal : TraceList n
  imagDiagonal : TraceList n
  realMixed : TraceList n
  imagMixed : TraceList n
  realIndex : TraceDiagram.PairedRows (n+1)
  imagIndex : TraceDiagram.PairedRows (n+1)
  realLifts : TraceDiagram.Mixed (n+1)
  imagLifts : TraceDiagram.Mixed (n+1)

namespace TraceLists

variable {n : ℕ} {Γ : List (Fm PTm n)} (u : TraceLists n) (S : ScanReference n)
  (a : MomentParameters n) (ℓ M : PTm n) (c d : Cut 2) (p : KeyedTerms n)

def retained : RetainedTables n :=
  let make := fun (t : TraceList n) mix e Y y =>
    t.retained S a ℓ mix e p.labels Y p.length M p.labelArg y
  ⟨make u.realDiagonal false c p.real p.realArg, make u.imagDiagonal false d p.imag p.imagArg,
   make u.realMixed true c p.real p.realArg, make u.imagMixed true d p.imag p.imagArg⟩

def reference : ScanReference n :=
  let count := fun (t : TraceList n) mix e Y y =>
    t.width S a ℓ mix e p.labels Y p.length M p.labelArg y
  let left := maximum (count u.realDiagonal false c p.real p.realArg)
    (count u.imagDiagonal false d p.imag p.imagArg)
  let right := maximum (count u.realMixed true c p.real p.realArg)
    (count u.imagMixed true d p.imag p.imagArg)
  { S with width := maximum left right, normalizer := a.cost }

def tests (G : PTm n) :=
  let same := fun (t : TraceList n) e Y y =>
    t.paired S a ℓ e p.labels Y p.length M p.labelArg y G
  let mix := fun (t : TraceList n) e Y y =>
    t.mixed S a ℓ e p.labels Y p.length M p.labelArg y G
  same u.realDiagonal c p.real p.realArg u.realIndex ⋏
    same u.imagDiagonal d p.imag p.imagArg u.imagIndex ⋏
    mix u.realMixed c p.real p.realArg u.realLifts ⋏
    mix u.imagMixed d p.imag p.imagArg u.imagLifts

theorem width_pos :
    Γ ⊢[PRAAx] le one (u.reference S a ℓ M c d p).width := by
  unfold reference
  refine le_trans (le_trans ?_ (maximum_left _ _)) (maximum_left _ _)
  exact u.realDiagonal.terms.positive_size _ _ _ _

theorem diagrams {G : PTm n}
    (h : Γ ⊢[PRAAx] (a.counted (u.reference S a ℓ M c d p)).localParameters.ready (identityMat a.m))
    (metric : Γ ⊢[PRAAx] a.latticeMetric G)
    (ok : Γ ⊢[PRAAx] u.tests S a ℓ M c d p G) :
    Γ ⊢[PRAAx] (u.retained S a ℓ M c d p).diagrams (u.reference S a ℓ M c d p) a ℓ M c d p := by
  let R := u.reference S a ℓ M c d p
  have same (v : TraceList n) (e : Cut 2) (Y : PTm 2) (y : PTm n) (w : TraceDiagram.PairedRows (n+1)) :=
    v.diagrams_of_paired R a ℓ e p.labels Y p.length M p.labelArg y (w := w) h metric
  have mix (v : TraceList n) (e : Cut 2) (Y : PTm 2) (y : PTm n) (w : TraceDiagram.Mixed (n+1)) :=
    v.diagrams_of_mixed R a ℓ e p.labels Y p.length M p.labelArg y (w := w) h metric
  refine .andI (same u.realDiagonal c p.real p.realArg u.realIndex ?_ ok.andE₁)
    (.andI (same u.imagDiagonal d p.imag p.imagArg u.imagIndex ?_ ok.andE₂.andE₁)
      (.andI (mix u.realMixed c p.real p.realArg u.realLifts ?_ ok.andE₂.andE₂.andE₁)
        (mix u.imagMixed d p.imag p.imagArg u.imagLifts ?_ ok.andE₂.andE₂.andE₂)))
  · exact le_trans (maximum_left _ _) (maximum_left _ _)
  · exact le_trans (maximum_right _ _) (maximum_left _ _)
  · exact le_trans (maximum_left _ _) (maximum_right _ _)
  exact le_trans (maximum_right _ _) (maximum_right _ _)

#print axioms width_pos
#print axioms diagrams

end TraceLists

end LeanProofs.IPRA.Analysis.PairedDiscriminants

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIsometryPairing

/-! Tables with orthonormal rows are closed under composition, and so
are tables with orthonormal columns. The adjoint exchanges the two
kinds. A coordinate map built in stages, such as a selection after a
compression, is therefore a coisometry as soon as each stage is one,
and the adjoint of an orthonormal column frame can serve as such a
map. No canonical-entry hypothesis is used: a double adjoint is
absorbed by the product next to it.

The trace of an identity table is its size. Hence the projector R* R
of a coisometry R with L rows has trace L, and so has F F* for a
frame F with L orthonormal columns. With
SpreadInducedAction.projection this gives both the orthogonality and
the dimension hypotheses of the Gram error bounds for these
projectors. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCoisometryComposition

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRightInverseRank (identityCells subst_identityCells)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone subst_qone)
open GaussianRationalLagrangeCardinals (delta_equal)
open SpreadMatrixTrace (tr diagonal diagonal_at ones cyclic same chain pre post flip assoc
  reverse_product)
open SpreadOrthogonalProjector (adjoint gram)
open SpreadProjectionPairing (orthogonal)
open SpreadMatrixCompression (rowGram)
open SpreadInducedAction (coisometry identity_at identity_of_same projection)
open SpreadTranslatedUnitary (isometry)
open SpreadNeighborPullAdjoint (absorb)
open SpreadIsometryPairing (absorb_left restored)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coisometry_comp {S R K L M : PTm n}
    (hs : Γ ⊢[PRAAx] coisometry S K L) (hr : Γ ⊢[PRAAx] coisometry R L M) :
    Γ ⊢[PRAAx] coisometry (rightMap S R K L M) K M := by
  let C := rightMap S R K L M
  have a := pre C K (reverse_product (Γ := Γ) S R K L M)
  have b := assoc (Γ := Γ) S R (rightMap (adjoint R L M) (adjoint S K L) M L K) K L M K
  have c := restored hr S (adjoint S K L) K K
  exact identity_of_same (chain a (chain b c)) hs

theorem frame_comp {U W K M N : PTm n}
    (hu : Γ ⊢[PRAAx] identityCells (gram U K M) M)
    (hw : Γ ⊢[PRAAx] identityCells (gram W M N) N) :
    Γ ⊢[PRAAx] identityCells (gram (rightMap U W K M N) K N) N := by
  let C := rightMap U W K M N
  have a := post C N (reverse_product (Γ := Γ) U W K M N)
  have b := assoc (Γ := Γ) (adjoint W M N) (adjoint U K M) C N M K N
  have c := restored hu (adjoint W M N) W N N
  exact identity_of_same (chain a (chain b c)) hw

theorem isometry_comp {U W L : PTm n}
    (hu : Γ ⊢[PRAAx] isometry U L) (hw : Γ ⊢[PRAAx] isometry W L) :
    Γ ⊢[PRAAx] isometry (rightMap U W L L L) L :=
  frame_comp hu hw

theorem coisometry_adjoint {F M L : PTm n}
    (h : Γ ⊢[PRAAx] identityCells (gram F M L) L) :
    Γ ⊢[PRAAx] coisometry (adjoint F M L) L M :=
  identity_of_same (absorb (adjoint F M L) F L M L) h

theorem frame_adjoint {R L M : PTm n} (h : Γ ⊢[PRAAx] coisometry R L M) :
    Γ ⊢[PRAAx] identityCells (gram (adjoint R L M) M L) L :=
  identity_of_same (absorb_left R (adjoint R L M) L M L) h

theorem identity_trace {I L : PTm n} (h : Γ ⊢[PRAAx] identityCells I L) :
    Γ ⊢[PRAAx] tr I L ≐ naturalPoint L := by
  refine (GaussianRationalPermutationSum.sum_recode diagonal L I).eqSymm.eqTrans
    (Prf.eqTrans ?_ (ones L))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_identityCells]
  simp only [diagonal_at]
  simpa only [inst2,subst_qone] using
    (identity_at _ _ _ _ h hi hi).eqTrans (delta_equal _ _ (.eqRefl _))

theorem coisometry_trace {R L M : PTm n} (hr : Γ ⊢[PRAAx] coisometry R L M) :
    Γ ⊢[PRAAx] tr (gram R L M) M ≐ naturalPoint L :=
  (cyclic (adjoint R L M) R M L).eqTrans (identity_trace hr)

theorem frame_trace {F M L : PTm n} (h : Γ ⊢[PRAAx] identityCells (gram F M L) L) :
    Γ ⊢[PRAAx] tr (rowGram F M L) M ≐ naturalPoint L :=
  (cyclic F (adjoint F M L) M L).eqTrans (identity_trace h)

theorem coisometry_projector {R L M : PTm n} (hr : Γ ⊢[PRAAx] coisometry R L M) :
    Γ ⊢[PRAAx] orthogonal (gram R L M) M ⋏ (tr (gram R L M) M ≐ naturalPoint L) :=
  .andI (projection R L M hr) (coisometry_trace hr)

#print axioms coisometry_comp
#print axioms frame_comp
#print axioms coisometry_adjoint
#print axioms frame_adjoint
#print axioms coisometry_projector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCoisometryComposition

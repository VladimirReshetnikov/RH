import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjugateIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceProducts

/-! The cleared trace dual is the adjoint of the adjugate.
Only integrality and the value of the determinant of the ordinary
trace form are required. The construction is uniform at all ranks. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical)
open GaussianTranslatedNonconstant (recode_eq recode_congr subst_recode)
open SourceCoefficientReductionSignedScalar (signed)
open SpreadMatrixTrace (post chain)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadNeighborIdentity (normal double)
open SpreadNeighborIntegral (integral subst_integral subst_integer)
open SpreadNeighborDiscriminantDual (dual)
open SpreadNeighborTraceProducts (real)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S N Δ : PTm n}

def traceDual (S N : PTm n) := adjoint (adjugate S N) N N

ipra_subst traceDual [subst_adjoint,subst_adjugate]

theorem canonical_entries (S N : PTm n) : Γ ⊢[PRAAx] normal (adjugate S N) N := by
  ipra_enter [hi,hj] using [subst_adjugate,subst_cell,subst_recode]
  have e := read (Syn.shift (Syn.shift S)) hi hj
  exact (recode_congr e).eqTrans ((recode_eq _ (scalar_det_canonical _ _)).eqTrans e.eqSymm)

theorem integral_dual (h : Γ ⊢[PRAAx] integral S N) :
    Γ ⊢[PRAAx] integral (traceDual S N) N := by
  have v := integral_adjugate h
  unfold traceDual
  ipra_enter [hi,hj] with [v] using [subst_adjoint,subst_adjugate,subst_integral,subst_integer,subst_cell]
  have m := SpreadNeighborResidueMatrix.entry v hj hi
  have e := SpreadNeighborIdentity.entry (canonical_entries (Syn.shift (Syn.shift S)) _) hj hi
  exact SpreadNeighborCoprimeClearing.replace
    ((adjoint_at _ _ _ _ _ hj hi).eqTrans ((real m).eqTrans e)).eqSymm m

theorem certificate (h : Γ ⊢[PRAAx] integral S N)
    (d : Γ ⊢[PRAAx] scalarDet S N ≐ signed Δ zero) :
    Γ ⊢[PRAAx] dual (traceDual S N) S Δ N := by
  refine .andI (integral_dual h) (chain (post S N (double (canonical_entries S N))) ?_)
  ipra_rw [d.eqSymm] using [SpreadNeighborDiscriminantMatrix.subst_diagonal,SpreadMatrixTrace.subst_same]
  exact identity S N

#print axioms certificate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborAdjugate

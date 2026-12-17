import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticOrder
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarIdempotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoFixedLine

/-! # Connectedness of the quadratic order by conjugation -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra

open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantOrder (dual_bounds)
open RationalImageProjector (connected fixed_coordinates scalar_coordinates subst_trivialIdempotent)
open RationalIndependentColumns (subst_idempotent)
open RationalMetricGraph (TraceOrder boundedOrder)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol basisTraceGram subst_basisTraceGram
  basisTraceGram_symmetric subst_inRegAlg)
open RationalSymmetricFactorization (positivePivots subst_positivePivots)
open RationalTwoByTwo (fixed_second first_line at00 at01)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c d x y z t : PTm n}

theorem connected_basis (piv : Γ ⊢[PRAAx] positivePivots (basisTraceGram (basis c) conjugation two) two) :
    Γ ⊢[PRAAx] connected (basis c) (stdCol two zero) two := by
  unfold connected
  ipra_enter [reg,idem] with [piv] using [subst_inRegAlg,subst_stdCol,subst_basis,subst_idempotent,
    subst_trivialIdempotent,subst_positivePivots,subst_basisTraceGram,subst_conjugation]
  ipra_scope p sh _
  have fix := fixed_coordinates (star (sh c)) piv reg idem
  have z := fixed_second (at00 _ _ _ _) (at01 _ _ _ _) fix
  exact scalar_coordinates (algebra (sh c)).andE₁ reg idem (first_line z)

theorem field (ok : Γ ⊢[PRAAx] (tables c d x y z t).valid) :
    Γ ⊢[PRAAx] isRatField (basis c) (stdCol two zero) two := by
  unfold TraceOrder.valid boundedOrder at ok
  ipra_rcases ok as ⟨_,s,_,_,_,w⟩
  have piv := (dual_bounds (basisTraceGram_symmetric _ _ _ _ s) w).andE₁
  exact RationalImageProjector.field (star c) piv (connected_basis piv)

#print axioms connected_basis
#print axioms field

end LeanProofs.IPRA.Analysis.RationalQuadratic

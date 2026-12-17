import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization

/-! # Splitting a rational idempotent in a basis of its own columns

Column selection uses the identity metric. Composing the coordinate reader
with E gives a retraction with the same kernel as E, even for an oblique
projection. The number of selected columns is the trace of E. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIdempotentBasis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (selectedRank reader coordinates selected_factorization
  select_prefix fixes_pivots idempotent idempotent_trace subst_coordinates)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace)
open RationalOrthogonalBasis (absorbBasis absorbIdx absorbIdxMatch subst_absorbBasis subst_absorbRank)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E m : PTm n}

def rank (E m : PTm n) := selectedRank (identityMat m) E m m
def basis (E m : PTm n) := absorbBasis (identityMat m) zero E m zero m
def left (E m : PTm n) := coordinates (identityMat m) E m m (rank E m)

ipra_subst rank [selectedRank,subst_absorbRank,subst_identityMat]
ipra_subst basis [subst_absorbBasis,subst_identityMat]
ipra_subst left [subst_coordinates,subst_identityMat,subst_rank]

theorem selected (E m : PTm n) :
    Γ ⊢[PRAAx] absorbIdxMatch (basis E m) E m zero (absorbIdx (identityMat m) zero E m zero m)
      (rank E m) m :=
  (select_prefix (identityMat m) E m m (rank E m) (sym m) (pivots m) (le_refl _)).andE₂

theorem reconstruct (E m : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (basis E m) (left E m) m (rank E m) m) E m m :=
  (selected_factorization (identityMat m) E m m (sym m) (pivots m)).andE₂.andE₁

theorem fixed (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] matEq (matMul E (basis E m) m m (rank E m)) (basis E m) m (rank E m) :=
  fixes_pivots h (selected E m)

theorem left_fixed (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] matEq (matMul (left E m) E (rank E m) m m) (left E m) (rank E m) m :=
  let R := reader (identityMat m) E m m (rank E m)
  matEq_trans (matMul_assoc R E E (rank E m) m m m) (matMul_congr_right R (rank E m) m m h)

theorem split (h : Γ ⊢[PRAAx] idempotent E m) :
    let r := rank E m
    let B := basis E m
    let L := left E m
    Γ ⊢[PRAAx] matEq (matMul B L m r m) E m m ⋏ matEq (matMul L B r m r) (identityMat r) r r := by
  intro r B L
  let R := reader (identityMat m) E m m r
  have read := (selected_factorization (identityMat m) E m m (sym (Γ := Γ) m) (pivots m)).andE₂.andE₂
  exact .andI (reconstruct E m) (matEq_trans (matMul_assoc R E B r m m r)
    (matEq_trans (matMul_congr_right R r m r (fixed h)) read))

theorem trace (h : Γ ⊢[PRAAx] idempotent E m) :
    Γ ⊢[PRAAx] matTrace E m ≐ natCode (rank E m) :=
  idempotent_trace (identityMat m) E m (sym m) (pivots m) h

#print axioms selected
#print axioms left_fixed
#print axioms split
#print axioms trace

end LeanProofs.IPRA.Analysis.RationalIdempotentBasis

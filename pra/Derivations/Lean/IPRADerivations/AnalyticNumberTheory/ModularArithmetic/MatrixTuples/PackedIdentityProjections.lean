import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityInvariant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedAverage

/-! # Projections onto the fixed spaces of the two identity fibres

For either side, the normalized sum is idempotent. A matrix has
all columns in its image precisely when each selected action fixes
those columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 26400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixFamilies (selectedAverage subst_selectedAverage)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F t A : PTm 2}
  {p a m h z b V d y s v W T j : PTm n}

def identityProjection (t A : PTm 2) (p a m h z b V d y : PTm n) :=
  let q := pw p (signatureDepth a m h)
  let u := keyArgs p a m h z zero zero zero (actionArgs b V d y)
  selectedAverage t A (keyCount p a m h) d u y (inst2 t (unit q m) u)

ipra_subst identityProjection [subst_selectedAverage,subst_keyCount,subst_inst2,subst_unit,
  subst_keyArgs,subst_actionArgs,subst_signatureDepth,subst_ap2]

theorem fixedAtIdentity.projection (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] fixedAtIdentity t A p a m h z b V d y (actionSum t A p a m h z b V d y)) :
    let J := identityProjection t A p a m h z b V d y
    Γ ⊢[PRAAx] idempotent J d ⋏ Fm.iff (fixedAtIdentity t A p a m h z b V d y X)
      (matEq (matMul J X d d d) X d d) := by
  have hc := identityOrder_pos t a m h z (actionArgs b V d y) hp
  exact .andI (selectedAverage.idempotent hc inv) (selectedAverage.fixed_iff X hc inv)

theorem pieceClass.sourceProjection (b V X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y) :
    let J := identityProjection sourceTag A p a m h z b V d y
    Γ ⊢[PRAAx] idempotent J d ⋏ Fm.iff (fixedAtIdentity sourceTag A p a m h z b V d y X)
      (matEq (matMul J X d d d) X d d) :=
  fixedAtIdentity.projection X hp (pieceClass.sourceFixed b V hp c act)

theorem pieceClass.targetProjection (b V X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y) :
    let J := identityProjection targetTag A p a m h z b V d y
    Γ ⊢[PRAAx] idempotent J d ⋏ Fm.iff (fixedAtIdentity targetTag A p a m h z b V d y X)
      (matEq (matMul J X d d d) X d d) :=
  fixedAtIdentity.projection X hp (pieceClass.targetFixed b V hp c act)

#print axioms fixedAtIdentity.projection
#print axioms pieceClass.sourceProjection
#print axioms pieceClass.targetProjection

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

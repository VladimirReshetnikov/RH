import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIdentityFixed
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRangeTransfer

/-! # Opposite products from maps on the fixed images

Both sums use the same representation A. The maps E and D are inverse
on those images, with each image sent into the opposite fixed space. -/

set_option autoImplicit false
set_option maxHeartbeats 1460000
set_option maxRecDepth 25700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalMatrixFamilies (transfer subst_transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A F : PTm 2}
  {p a m h z c V d y E D s v W T j : PTm n}

def mapsFixedImages (A : PTm 2) (p a m h z c V d y E D : PTm n) :=
  let S := actionSum sourceTag A p a m h z c V d y
  let T := actionSum targetTag A p a m h z c V d y
  let f := matMul E T d d d
  let g := matMul D S d d d
  fixedAtIdentity sourceTag A p a m h z c V d y f ⋏
  fixedAtIdentity targetTag A p a m h z c V d y g ⋏
  matEq (matMul E g d d d) S d d ⋏ matEq (matMul D f d d d) T d d

def forwardTransfer (A : PTm 2) (p a m h z c V d y E : PTm n) :=
  transfer (identityOrder sourceTag p a m h z (actionArgs c V d y)) E
    (actionSum targetTag A p a m h z c V d y) d

def backwardTransfer (A : PTm 2) (p a m h z c V d y D : PTm n) :=
  matMul D (actionSum sourceTag A p a m h z c V d y) d d d

ipra_subst mapsFixedImages [subst_fixedAtIdentity,subst_matEq,subst_matMul,subst_actionSum]
ipra_subst forwardTransfer [subst_transfer,subst_identityOrder,subst_actionArgs,subst_actionSum]
ipra_subst backwardTransfer [subst_matMul,subst_actionSum]

theorem mapsFixedImages.products (hp : Γ ⊢[PRAAx] prime p)
    (pc : Γ ⊢[PRAAx] pieceClass F p a m s v z W T j)
    (maps : Γ ⊢[PRAAx] mapsFixedImages A p a m h z c V d y E D) :
    let f := forwardTransfer A p a m h z c V d y E
    let g := backwardTransfer A p a m h z c V d y D
    Γ ⊢[PRAAx] matEq (matMul f g d d d) (actionSum sourceTag A p a m h z c V d y) d d ⋏
      matEq (matMul g f d d d) (actionSum targetTag A p a m h z c V d y) d d := by
  ipra_obtain ⟨hf,hg,inv,rev⟩ := maps
  have hr := identityOrder_pos sourceTag a m h z (actionArgs c V d y) hp
  exact .andI (transfer.product hr (fixedAtIdentity.target hp pc hg) inv)
    (transfer.reverse hr (fixedAtIdentity.sum hf) rev)

#print axioms mapsFixedImages.products

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

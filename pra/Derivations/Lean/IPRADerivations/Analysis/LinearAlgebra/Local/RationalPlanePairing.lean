import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionLoss
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Pairings across a local splitting

A row annihilating A pairs trivially with any column on which A
acts by p^e, with e digits lost. An intertwiner carries such columns
between two spaces. Taking the same action on both spaces recovers
the commuting case. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixValuation
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e k A K U B Z m b r A' S d : PTm n}

theorem vanish_pairing (hp : Γ ⊢[PRAAx] prime p)
    (iu : Γ ⊢[PRAAx] integralRect p U r m) (ib : Γ ⊢[PRAAx] integralRect p B m b)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat (e+k)))
    (ab : Γ ⊢[PRAAx] modAt p (e+k) (matMul A B m m b) (scaleMat (natCode (pw p e)) B m b) m b) :
    Γ ⊢[PRAAx] bound p (matMul U B r m b) r b (ZT.ofNat k) := by
  have small := of_equal hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (integral_right hp ua ib)
  refine cancel_power_bound (e := e) hp (of_equal hp ?_ (transfer hp small (leftAt hp iu ab)))
  ipra_mat_expr

theorem intertwine_columns (hp : Γ ⊢[PRAAx] prime p)
    (iS : Γ ⊢[PRAAx] integralRect p S m d) (ib : Γ ⊢[PRAAx] integralRect p B d b)
    (comm : Γ ⊢[PRAAx] modAt p k (matMul A S m m d) (matMul S A' m d d) m d)
    (ab : Γ ⊢[PRAAx] modAt p k (matMul A' B d d b) (scaleMat (natCode (pw p e)) B d b) d b) :
    Γ ⊢[PRAAx] modAt p k (matMul A (matMul S B m d b) m m b)
      (scaleMat (natCode (pw p e)) (matMul S B m d b) m b) m b := by
  refine transAt hp (transAt hp (eqAt hp (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))
    (rightAt hp comm ib)) ?_
  refine congrAt hp (leftAt hp iS ab) (matMul_assoc _ _ _ _ _ _ _) ?_
  ipra_mat_expr

theorem transition_pairing (hp : Γ ⊢[PRAAx] prime p)
    (iS : Γ ⊢[PRAAx] integralRect p S m d)
    (iu : Γ ⊢[PRAAx] integralRect p U r m) (ib : Γ ⊢[PRAAx] integralRect p B d b)
    (comm : Γ ⊢[PRAAx] modAt p (e+k) (matMul A S m m d) (matMul S A' m d d) m d)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat (e+k)))
    (ab : Γ ⊢[PRAAx] modAt p (e+k) (matMul A' B d d b) (scaleMat (natCode (pw p e)) B d b) d b) :
    Γ ⊢[PRAAx] bound p (matMul U (matMul S B m d b) r m b) r b (ZT.ofNat k) :=
  vanish_pairing hp iu (integralRect_matMul _ _ _ _ _ _ hp iS ib) ua
    (intertwine_columns hp iS ib comm ab)

theorem commute_columns (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ib : Γ ⊢[PRAAx] integralRect p B m b)
    (comm : Γ ⊢[PRAAx] modAt p k (matMul A K m m m) (matMul K A m m m) m m)
    (ab : Γ ⊢[PRAAx] modAt p k (matMul A B m m b) (scaleMat (natCode (pw p e)) B m b) m b) :
    Γ ⊢[PRAAx] modAt p k (matMul A (matMul K B m m b) m m b)
      (scaleMat (natCode (pw p e)) (matMul K B m m b) m b) m b :=
  intertwine_columns hp ik ib comm ab

theorem invariant_plane (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (iu : Γ ⊢[PRAAx] integralRect p U r m) (ib : Γ ⊢[PRAAx] integralRect p B m b)
    (comm : Γ ⊢[PRAAx] modAt p (e+k) (matMul A K m m m) (matMul K A m m m) m m)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat (e+k)))
    (ab : Γ ⊢[PRAAx] modAt p (e+k) (matMul A B m m b) (scaleMat (natCode (pw p e)) B m b) m b) :
    Γ ⊢[PRAAx] bound p (matMul U (matMul K B m m b) r m b) r b (ZT.ofNat k) :=
  transition_pairing hp ik iu ib comm ua ab

theorem radical_blocks (hp : Γ ⊢[PRAAx] prime p)
    (iz : Γ ⊢[PRAAx] integralRect p Z m m)
    (iu : Γ ⊢[PRAAx] integralRect p U r m) (ib : Γ ⊢[PRAAx] integralRect p B m b)
    (ua : Γ ⊢[PRAAx] bound p (matMul U A r m m) r m (ZT.ofNat (e+k)))
    (ab : Γ ⊢[PRAAx] modAt p (e+k) (matMul A B m m b) (scaleMat (natCode (pw p e)) B m b) m b)
    (za : Γ ⊢[PRAAx] bound p (matMul Z A m m m) m m (ZT.ofNat (e+k)))
    (az : Γ ⊢[PRAAx] modAt p (e+k) (matMul A Z m m m) (scaleMat (natCode (pw p e)) Z m m) m m) :
    Γ ⊢[PRAAx] bound p (matMul U Z r m m) r m (ZT.ofNat k) ⋏
      bound p (matMul Z B m m b) m b (ZT.ofNat k) :=
  .andI (vanish_pairing hp iu iz ua az) (vanish_pairing hp iz ib za ab)

#print axioms vanish_pairing
#print axioms intertwine_columns
#print axioms transition_pairing
#print axioms commute_columns
#print axioms invariant_plane
#print axioms radical_blocks

end LeanProofs.IPRA.Analysis.RationalSlicedFrame

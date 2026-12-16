import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing

/-! # Restricting pairings and their differences to two column families

The two families use independent changes of columns. This allows a
single identity on generating columns to serve all local lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalMetricPairing

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalLocalOptimalCarry (transpose_congr_matEq transpose_matMul)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matMul_sub_left matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pairing_change {G G' X X' Y Y' a m : PTm n}
    (g : Γ ⊢[PRAAx] matEq G G' a a)
    (x : Γ ⊢[PRAAx] matEq X X' a m) (y : Γ ⊢[PRAAx] matEq Y Y' a m) :
    Γ ⊢[PRAAx] matEq (pairing G X Y a m) (pairing G' X' Y' a m) m m := by
  have left := matEq_trans (matMul_congr_left G m a a (transpose_congr_matEq x))
    (matMul_congr_right _ m a a g)
  exact matEq_trans (matMul_congr_left Y m a m left) (matMul_congr_right _ m a m y)

theorem pairing_restrict (G X Y L R a r m : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (pairing G X Y a r) L R r m)
      (pairing G (matMul X L a r m) (matMul Y R a r m) a m) m m := by
  let T := transpose L r m
  let S := transpose X a r
  have left := matEq_symm (matMul_assoc (Γ := Γ) T (matMul S G r a a) Y m r a r)
  have adj := matEq_trans (matMul_congr_left G m a a (transpose_matMul (Γ := Γ) X L a r m))
    (matMul_assoc T S G m r a a)
  exact matEq_trans (matMul_congr_left R m r m left)
    (matEq_trans (matMul_assoc _ Y R m a r m)
      (matMul_congr_left _ m a m (matEq_symm adj)))

theorem pairing_subtract (G H L R r m : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (matSub G H r r) L R r m)
      (matSub (pairing G L R r m) (pairing H L R r m) m m) m m :=
  matEq_trans (matMul_congr_left R m r m (matMul_sub_right _ G H m r r))
    (matMul_sub_left _ _ R m r m)

theorem restrict_difference (G H X Y U V L R a b r m : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (matSub (pairing G X Y a r) (pairing H U V b r) r r) L R r m)
      (matSub (pairing G (matMul X L a r m) (matMul Y R a r m) a m)
        (pairing H (matMul U L b r m) (matMul V R b r m) b m) m m) m m :=
  matEq_trans (pairing_subtract _ _ L R r m)
    (matSub_congr_matEq (pairing_restrict _ _ _ _ _ _ _ _) (pairing_restrict _ _ _ _ _ _ _ _))

#print axioms pairing_change
#print axioms restrict_difference

end LeanProofs.IPRA.Analysis.RationalMetricPairing

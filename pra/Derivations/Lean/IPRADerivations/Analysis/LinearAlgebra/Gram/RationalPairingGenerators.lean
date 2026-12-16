import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingShear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRestriction

/-! # Restrict the difference identity on generators to two local lifts

The two changes of columns may be different. Their images in the
source space need only agree with the desired columns modulo the
equalizer of the isometries. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq metricGram)
open RationalMetricPairing (pairing pairing_change restrict_difference)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftDifference (J K N W a m : PTm n) :=
  matSub (pairing J N W a m) (pairing J N (matMul K W a a m) a m) m m

theorem restrict_lifts (J K N W L R a r m : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (liftDifference J K N W a r) L R r m)
      (liftDifference J K (matMul N L a r m) (matMul W R a r m) a m) m m :=
  matEq_trans (restrict_difference J J N W N (matMul K W a a r) L R a a r m)
    (matSub_congr_matEq (matEq_refl _ m m)
      (pairing_change (matEq_refl J a a) (matEq_refl _ a m) (matMul_assoc K W R a a r m)))

theorem restrict_columns (G H U V P Q L R X Y b r m : PTm n)
    (x : Γ ⊢[PRAAx] matEq (matMul P L b r m) X b m)
    (y : Γ ⊢[PRAAx] matEq (matMul Q R b r m) Y b m) :
    Γ ⊢[PRAAx] matEq (pairing (pairingDifference G H U V P Q b r) L R r m)
      (pairingDifference G H U V X Y b m) m m := by
  have l := matEq_trans (matMul_assoc U P L b b r m) (matMul_congr_right U b b m x)
  have t := matEq_trans (matMul_assoc V Q R b b r m) (matMul_congr_right V b b m y)
  exact matEq_trans (restrict_difference H G P Q (matMul U P b b r) (matMul V Q b b r) L R b b r m)
    (matSub_congr_matEq (pairing_change (matEq_refl H b b) x y) (pairing_change (matEq_refl G b b) l t))

theorem difference_on_lifts (J K N W G H U V P Q X Y A B L R a b r m : PTm n)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b)
    (base : Γ ⊢[PRAAx] matEq (liftDifference J K N W a r) (pairingDifference G H U V P Q b r) r r)
    (x : Γ ⊢[PRAAx] matEq (matMul P L b r m) (matAdd X A b m) b m)
    (y : Γ ⊢[PRAAx] matEq (matMul Q R b r m) (matAdd Y B b m) b m)
    (ha : Γ ⊢[PRAAx] matEq (matMul U A b b m) (matMul V A b b m) b m)
    (hb : Γ ⊢[PRAAx] matEq (matMul U B b b m) (matMul V B b b m) b m) :
    Γ ⊢[PRAAx] matEq (liftDifference J K (matMul N L a r m) (matMul W R a r m) a m)
      (pairingDifference G H U V X Y b m) m m :=
  matEq_trans (matEq_symm (restrict_lifts J K N W L R a r m))
    (matEq_trans (pairing_change base (matEq_refl L r m) (matEq_refl R r m))
      (matEq_trans (restrict_columns G H U V P Q L R _ _ b r m x y)
        (shear_invariance G H U V X Y A B b m hu hv ha hb)))

#print axioms difference_on_lifts

end LeanProofs.IPRA.Analysis.PairedDiscriminants

import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameWeightedIncidence

/-! # Destination indicators on a coordinate line

Count only nonzero source vectors. If every nonzero vector on the
coordinate line has destination j, the indicator of destination k
has constant value [j = k] there. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {g : PTm 2} {p t i Z y j : PTm n}

def destinationBit (g : PTm 2) : PTm 2 :=
  monus one (eqb (var 0) zero) * eqb (inst2 g (var 0) (fstT (var 1))) (sndT (var 1))

theorem destinationBit_at (g : PTm 2) (Z y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (destinationBit g) Z (pairT y k) ≐
      monus one (eqb Z zero) * eqb (inst2 g Z y) k := by
  ipra_eval! [destinationBit,subst_eqb,subst_inst2]

theorem destinationBit_zero (g : PTm 2) (y k : PTm n) :
    Γ ⊢[PRAAx] inst2 (destinationBit g) zero (pairT y k) ≐ zero :=
  (destinationBit_at g zero y k).eqTrans
    (mul_eq_zero_of_left (Common.eqb_compl_zero_of_eq (.eqRefl zero)))

theorem destinationBit_nonzero (g : PTm 2) (y k : PTm n) (nz : Γ ⊢[PRAAx] neg (Z ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (destinationBit g) Z (pairT y k) ≐ eqb (inst2 g Z y) k :=
  (destinationBit_at g Z y k).eqTrans
    ((congrMul (Common.eqb_compl_one_of_ne nz) (.eqRefl _)).eqTrans (IPRA.one_mul _))

theorem destinationBit_lineValue (k : PTm n) (fixes : Γ ⊢[PRAAx] lineValue g p t i y j) :
    Γ ⊢[PRAAx] lineValue (destinationBit g) p t i (pairT y k) (eqb j k) := by
  unfold lineValue
  ipra_enter [hz,nz,onLine] with [fixes] using
    [subst_lineValue,subst_onCoordinateLine,subst_inst2,subst_pairT,subst_eqb]
  exact (destinationBit_nonzero g _ _ nz).eqTrans
    (Common.congrEqb (lineValue_at fixes hz nz onLine) (.eqRefl _))

#print axioms destinationBit_at
#print axioms destinationBit_zero
#print axioms destinationBit_nonzero
#print axioms destinationBit_lineValue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

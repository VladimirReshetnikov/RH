import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicPowerTrace
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerTraceResidue

/-! # Cyclic power traces of packed products

The ordinary integral lift respects multiplication up to the
precision of the modulus. Thus the power traces read at any
coarser precision agree on XY and YX, even for nonunits. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power trace_power_cyclic)
open RationalMatrixAlgebra (matMul integralRect_matMul)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMatrixValuation (modAt lowerAt powerTraceResidue_eq_of_modAt)
open RationalPrimeDivisibility (scalarResidue subst_scalarResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k s m l d X Y : PTm n}

theorem rationalLift_mul_modAt (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m l))
    (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) l d)) :
    let q := pw p k
    Γ ⊢[PRAAx] modAt p k (rationalLift q m d (mul q m l d X Y))
      (matMul (rationalLift q m l X) (rationalLift q l d Y) m l d) m d := by
  have ix := integral_rationalLift (pw p k) m l X hp
  have iy := integral_rationalLift (pw p k) l d Y hp
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine modAt_of_localPack_eq hp (integral_rationalLift _ _ _ _ hp)
    (integralRect_matMul _ _ _ _ _ _ hp ix iy) ?_
  refine (localPack_rationalLift_self hp (mul_lt m l d X Y pos)).eqTrans ?_
  refine .eqSymm ((localPack_mul k hp ix iy).eqTrans ?_)
  ipra_rw [localPack_rationalLift_self hp hx,localPack_rationalLift_self hp hy] using [subst_mul]

def liftedPowerTrace (p k s m i X : PTm n) :=
  scalarResidue p s (matTrace (power (rationalLift (pw p k) m m X) m i) m)

ipra_subst liftedPowerTrace [subst_scalarResidue,RationalMatrixTraceAndProjectors.subst_matTrace,
  RationalCyclicAction.subst_power,subst_rationalLift,pw,subst_ap2]

theorem liftedPowerTrace_mul (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le s k)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m))
    (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m)) :
    let q := pw p k
    Γ ⊢[PRAAx] liftedPowerTrace p k s m i (mul q m m m X Y) ≐
      scalarResidue p s (matTrace (power (matMul (rationalLift q m m X)
        (rationalLift q m m Y) m m m) m i) m) :=
  powerTraceResidue_eq_of_modAt i hp (integral_rationalLift _ _ _ _ hp)
    (integralRect_matMul _ _ _ _ _ _ hp (integral_rationalLift _ _ _ _ hp)
      (integral_rationalLift _ _ _ _ hp)) (lowerAt hs (rationalLift_mul_modAt hp hx hy))

theorem liftedPowerTrace_cyclic (i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] le s k)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p k) m m))
    (hy : Γ ⊢[PRAAx] lt Y (size (pw p k) m m)) :
    let q := pw p k
    Γ ⊢[PRAAx] liftedPowerTrace p k s m i (mul q m m m X Y) ≐
      liftedPowerTrace p k s m i (mul q m m m Y X) := by
  refine (liftedPowerTrace_mul i hp hs hx hy).eqTrans
    (.eqTrans ?_ (liftedPowerTrace_mul i hp hs hy hx).eqSymm)
  ipra_rw [trace_power_cyclic (rationalLift (pw p k) m m X) (rationalLift (pw p k) m m Y) m i]
    using [subst_scalarResidue]

#print axioms rationalLift_mul_modAt
#print axioms liftedPowerTrace_mul
#print axioms liftedPowerTrace_cyclic

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

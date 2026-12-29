import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalScaling
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement

/-! # Packing a scaled section and an intertwining relation

Each congruence is checked on integral endpoints. Multipliers remain
arbitrary naturals, including multiples of the entire modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matMul integralRect integralRect_matMul)
open RationalMatrixHorner (integralRect_scalarMat)
open RationalMatrixScaling (scaleMat scalarMat integralRect_scaleMat)
open RationalMatrixValuation (modAt)
open RationalPrimeDivisibility (nat_integral)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m d U V Y S a D r : PTm n}

theorem localPack_scaled_section (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iu : Γ ⊢[PRAAx] integralRect p U m d) (iv : Γ ⊢[PRAAx] integralRect p V d m)
    (eq : Γ ⊢[PRAAx] modAt p k (matMul U V m d m) (scalarMat (natCode a) m) m m) :
    Γ ⊢[PRAAx] mul (pw p k) m d m (localPack p k m d U) (localPack p k d m V) ≐
      scalarMatrix (pw p k) m a :=
  ipra_chain [← localPack_mul k hp iu iv,
    localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp iu iv)
      (integralRect_scalarMat m hp (nat_integral p a hp)) eq,
    localPack_natScalar m a hp hk]

theorem localPack_scaled_intertwining (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iu : Γ ⊢[PRAAx] integralRect p U m d) (iy : Γ ⊢[PRAAx] integralRect p Y m m)
    (iz : Γ ⊢[PRAAx] integralRect p S d d)
    (act : Γ ⊢[PRAAx] modAt p k (matMul (scaleMat (natCode D) Y m m) U m m d)
      (matMul U (scaleMat (natCode r) S d d) m d d) m d) :
    let Q := pw p k
    Γ ⊢[PRAAx] mul Q m m d (mul Q m m m (scalarMatrix Q m D) (localPack p k m m Y))
        (localPack p k m d U) ≐
      mul Q m d d (localPack p k m d U)
        (mul Q d d d (scalarMatrix Q d r) (localPack p k d d S)) := by
  have a := integralRect_scaleMat _ _ _ _ _ hp (nat_integral p D hp) iy
  have b := integralRect_scaleMat _ _ _ _ _ hp (nat_integral p r hp) iz
  exact ipra_chain [← mul_eq _ _ _ _ (localPack_natScale D hp hk iy) (.eqRefl _),
    ← localPack_mul k hp a iu,
    localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp a iu)
      (integralRect_matMul _ _ _ _ _ _ hp iu b) act,
    localPack_mul k hp iu b, mul_eq _ _ _ _ (.eqRefl _) (localPack_natScale r hp hk iz)]

#print axioms localPack_scaled_section
#print axioms localPack_scaled_intertwining

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

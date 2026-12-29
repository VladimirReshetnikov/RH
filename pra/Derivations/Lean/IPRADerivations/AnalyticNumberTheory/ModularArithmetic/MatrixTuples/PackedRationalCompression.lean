import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompression
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalUnits

/-! # Reducing a rational section and its quotient action

A right inverse and the identity P Z P = P Z are needed only
modulo p^k. Compute the three packed matrices separately. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matMul integralRect identityMat integralRect_identityMat integralRect_matMul)
open RationalMatrixValuation (modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m t H J Z : PTm n}

theorem localPack_section (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ih : Γ ⊢[PRAAx] integralRect p H m t) (ij : Γ ⊢[PRAAx] integralRect p J t m)
    (sect : Γ ⊢[PRAAx] modAt p k (matMul H J m t m) (identityMat m) m m) :
    Γ ⊢[PRAAx] mul (pw p k) m t m (localPack p k m t H) (localPack p k t m J) ≐
      unit (pw p k) m :=
  ipra_chain [← localPack_mul k hp ih ij,
    localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp ih ij)
      (integralRect_identityMat _ _ hp) sect,localPack_identity m hp hk]

theorem localPack_quotientStable (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] integralRect p H m t) (ij : Γ ⊢[PRAAx] integralRect p J t m)
    (iz : Γ ⊢[PRAAx] integralRect p Z t t)
    (stable : let P := matMul J H t m t
      let T := matMul P Z t t t
      Γ ⊢[PRAAx] modAt p k (matMul T P t t t) T t t) :
    Γ ⊢[PRAAx] quotientStable (pw p k) m t (localPack p k m t H)
      (localPack p k t m J) (localPack p k t t Z) := by
  have a := integralRect_matMul _ _ _ _ _ _ hp ij ih
  have b := integralRect_matMul _ _ _ _ _ _ hp a iz
  have e := localPack_eq_of_modAt hp (integralRect_matMul _ _ _ _ _ _ hp b a) b stable
  have f := localPack_mul k hp ij ih
  have g := (localPack_mul k hp a iz).eqTrans (mul_eq _ _ _ _ f (.eqRefl _))
  exact ipra_chain [← mul_eq _ _ _ _ g f,← localPack_mul k hp b a,e,g]

theorem localPack_compression (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] integralRect p H m t) (ij : Γ ⊢[PRAAx] integralRect p J t m)
    (iz : Γ ⊢[PRAAx] integralRect p Z t t) :
    Γ ⊢[PRAAx] localPack p k m m (matMul (matMul H Z m t t) J m t m) ≐
      compression (pw p k) m t (localPack p k m t H) (localPack p k t t Z) (localPack p k t m J) :=
  ipra_chain [localPack_mul k hp (integralRect_matMul _ _ _ _ _ _ hp ih iz) ij,
    mul_eq _ _ _ _ (localPack_mul k hp ih iz) (.eqRefl _)]

#print axioms localPack_section
#print axioms localPack_quotientStable
#print axioms localPack_compression

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

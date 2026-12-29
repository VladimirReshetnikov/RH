import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePrimitivePath

/-! # Scaling and translating rational actions in residue coordinates

The natural multiplier can exceed the precision modulus. Only its
remainder enters the packed scalar action. The additive shift may be
any rational code integral at the chosen prime. -/

set_option autoImplicit false
set_option maxHeartbeats 915000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixAlgebra (integralRect identityMat integralRect_identityMat integralRect_matMul
  matEq_trans matMul_id_right)
open RationalMatrixHorner (integralRect_scalarMat)
open RationalMatrixScaling (scaleMat scalarMat integralRect_scaleMat scaleMat_eq_mul_left)
open RationalPrimeDivisibility (scalarResidue scalar_residue nat_integral residues q_agree_embed)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m d A W c : PTm n}

theorem localPack_natScalar (m a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] localPack p k m m (scalarMat (natCode a) m) ≐ scalarMatrix (pw p k) m a := by
  have e := residues hp (q_agree_embed hp (scalar_residue p k _ hp (nat_integral p a hp)))
  exact (localPack_scalarMat m hp hk).eqTrans
    (scalarMatrix_congr m (le_trans hp.andE₁ (le_base_pw hk)) e.eqSymm)

theorem localPack_natScale (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] integralRect p A m d) :
    Γ ⊢[PRAAx] localPack p k m d (scaleMat (natCode a) A m d) ≐
      mul (pw p k) m m d (scalarMatrix (pw p k) m a) (localPack p k m d A) := by
  have h := nat_integral p a hp
  have hs := integralRect_scalarMat m hp h
  exact ipra_chain [localPack_congr k hp (integralRect_scaleMat _ _ _ _ _ hp h ha)
    (integralRect_matMul _ _ _ _ _ _ hp hs ha) (scaleMat_eq_mul_left _ _ _ _),
    localPack_mul k hp hs ha, mul_eq _ _ _ _ (localPack_natScalar m a hp hk) (.eqRefl _)]

theorem localPack_linearMatrix (r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hw : Γ ⊢[PRAAx] integralRect p W m m)
    (hc : Γ ⊢[PRAAx] integral p c) :
    Γ ⊢[PRAAx] localPack p k m m (matAdd (scaleMat (natCode r) W m m)
      (scaleMat c (identityMat m) m m) m m) ≐
      linearMatrix (pw p k) m r (scalarResidue p k c) (localPack p k m m W) := by
  have hi := integralRect_scaleMat _ _ _ _ _ hp hc (integralRect_identityMat p m hp)
  have e := localPack_congr k hp hi (integralRect_scalarMat m hp hc)
    (matEq_trans (scaleMat_eq_mul_left c (identityMat m) m m) (matMul_id_right _ _ _))
  exact (localPack_add k hp (integralRect_scaleMat _ _ _ _ _ hp (nat_integral p r hp) hw) hi).eqTrans
    (add_eq _ _ _ (localPack_natScale r hp hk hw) (e.eqTrans (localPack_scalarMat m hp hk)))

#print axioms localPack_natScalar
#print axioms localPack_natScale
#print axioms localPack_linearMatrix

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

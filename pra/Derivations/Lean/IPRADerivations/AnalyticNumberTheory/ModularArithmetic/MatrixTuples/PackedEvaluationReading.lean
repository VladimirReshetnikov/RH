import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationTranslation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAffineIntertwining
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimitiveClearing
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalIntertwining
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedEvaluationProjection

/-! # The same local comparison works for every translate

Compare the rational evaluation of A to W in an integral basis up
to a loss of l digits. The evaluation of A need not be integral.
For a shift by Z only its scalar evaluation must be cleared, and
the original comparison is used at the precision for A + I ⊗ Z. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalBlockTriangular (integralRect_matAdd)
open RationalCharacteristicVariation (blockTranslate)
open RationalLocalInversion (clearMat integralRect_clearMat)
open RationalMatrixAlgebra (integralRect subst_integralRect matMul subst_matMul
  integralRect_identityMat integralRect_matMul)
open RationalMatrixScaling (scalarMat subst_scalarMat integralRect_scaleMat)
open RationalMatrixValuation (modAt subst_modAt affine_intertwining cleared_scalar_integral)
open RationalPrimeDivisibility (nat_integral scalarResidue)
open RationalPrimeValuationOrder (clearExp)
open RationalSignedInteger (natCode subst_natCode)
open RationalSplitColumn (rationalEvaluation scalarEvaluation readRow_integral
  inject_integral evaluation_clear_translate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m h u L l T U V W : PTm n}

def rationalReading (p k m T l U V W : PTm n) :=
  integralRect p U m m ⋏ integralRect p V m m ⋏ integralRect p W m m ⋏
    modAt p k (matMul U V m m m) (scalarMat (natCode (pw p l)) m) m m ⋏
    modAt p k (matMul W U m m m) (matMul U T m m m) m m

ipra_subst rationalReading [subst_integralRect,subst_modAt,subst_matMul,subst_scalarMat,
  subst_natCode,subst_ap2]

theorem reading_translate (A Z j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (col : Γ ⊢[PRAAx] integralRect p u h one) (row : Γ ⊢[PRAAx] integralRect p L one h)
    (read : let k := readPrecision p (blockTranslate A Z m h) (m*h) j l
      Γ ⊢[PRAAx] rationalReading p k m (rationalEvaluation m h u L A) l U V W) :
    let X := blockTranslate A Z m h
    let a := readPrecision p X (m*h) j l
    let z := scalarEvaluation h u L Z
    let r := pw p (clearExp p z)
    let s := scalarResidue p a (multiply (natCode r) z)
    let Y := linearMatrix (pw p a) m r s (localPack p a m m W)
    Γ ⊢[PRAAx] basisReading p X m h u L j l (localPack p a m m U) (localPack p a m m V) r Y := by
  intro X a z r s Y
  ipra_obtain ⟨iu,iv,iw,sect,act⟩ := read
  have ha := readPrecision_pos (Γ := Γ) p X (m*h) j l
  have iz := integralRect_clearMat p X (m*h) (m*h) hp
  have is := integralRect_matMul _ _ _ _ _ _ hp
    (integralRect_matMul _ _ _ _ _ _ hp (readRow_integral m hp row) iz) (inject_integral m hp col)
  have ic := cleared_scalar_integral z hp
  have iy := integralRect_matAdd _ _ _ _ _ hp
    (integralRect_scaleMat _ _ _ _ _ hp (nat_integral p r hp) iw)
    (integralRect_scaleMat _ _ _ _ _ hp ic (integralRect_identityMat p m hp))
  have rel := affine_intertwining r hp act (evaluation_clear_translate p m h u L A Z)
  have packed := localPack_scaled_intertwining hp ha iu iy is rel
  have eq := localPack_linearMatrix r hp ha iw ic
  exact .andI (localPack_scaled_section hp ha iu iv sect)
    ((mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) eq.eqSymm) (.eqRefl _)).eqTrans packed)

#print axioms reading_translate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

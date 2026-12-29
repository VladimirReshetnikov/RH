import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFieldPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePrimitivePath
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedClearedProjection

/-! # Excluding a field determinant power at a projected raising path

The source is a rational action of dimension mh. The quotient
has dimension m. A relation on the field grid forces a zero power
at exponent mh, which descends to the quotient even when clearing
denominators costs precision. The positive path excludes this. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalCharacteristicVariation (fieldPowerGrid fieldPower_nilpotent blockTranslate)
open RationalCyclicAction (power)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2}
  {p m i X t j l r s Y H J x k B C R A Z E u h : PTm n}

theorem projected_power_nonzero (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i m)
    (proj : Γ ⊢[PRAAx] clearedProjection p X t j l r Y m H J)
    (path : Γ ⊢[PRAAx] primitivePath U (pw p (readPrecision p X t j l)) p m i x k B C R r s Y) :
    Γ ⊢[PRAAx] neg (matEq (power X t j) (zeroMat t t) t t) := by
  have pos := readPrecision_pos (Γ := Γ) p X t j l
  have nz := primitivePath_nonzero j hp hm hi (le_trans hp.andE₁ (le_base_pw pos))
    (Common.dvd_pw p pos) path
  ipra_enter [nil] with [nz,hp,proj]
  exact nz.impE (clearedProjection_nilpotent hp proj nil)

theorem no_fieldPowerGrid (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (proj : Γ ⊢[PRAAx] clearedProjection p (blockTranslate A Z m h) (m*h) (m*h) l r Y m H J)
    (path : let q := pw p (readPrecision p (blockTranslate A Z m h) (m*h) (m*h) l)
      Γ ⊢[PRAAx] primitivePath U q p m i x k B C R r s Y) :
    Γ ⊢[PRAAx] neg (fieldPowerGrid A Z m h) := by
  have nz := projected_power_nonzero hp hm hi proj path
  ipra_enter [obs] with [field,hh,ha,hz,nz]
  exact nz.impE (fieldPower_nilpotent field hh ha hz obs)

#print axioms projected_power_nonzero
#print axioms no_fieldPowerGrid

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

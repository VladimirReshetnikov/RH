import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRegularReader
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompressionBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedClearedProjection

/-! # Constructing a split projection by evaluation and a change of basis

For X acting in the regular representation, first clear its
denominators and evaluate the cleared action on the normalized row.
The remaining comparison takes place entirely in dimension m.
The basis map and its inverse may compose to p^l times the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isBlockAlgMat isBlockAlgMat_scale)
open RationalLocalInversion (clearMat subst_clearMat clearMatExp subst_clearMatExp clearMatScale
  integralRect_clearMat)
open RationalSplitColumn (unitBasisEigenrow)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m h E u L X j l U V r Y : PTm n}

def basisReading (p X m h u L j l U V r Y : PTm n) :=
  let k := readPrecision p X (m*h) j l
  let Q := pw p k
  let D := pw p (clearMatExp p X (m*h) (m*h))
  let W := evaluated p k m h u L (clearMat p X (m*h) (m*h))
  mul Q m m m U V ≐ scalarMatrix Q m (pw p l) ⋏
    mul Q m m m (mul Q m m m (scalarMatrix Q m D) Y) U ≐
      mul Q m m m U (mul Q m m m (scalarMatrix Q m r) W)

ipra_subst basisReading [subst_readPrecision,subst_ap2,subst_clearMatExp,subst_evaluated,subst_clearMat,
  subst_mul,subst_scalarMatrix]

theorem evaluation_projection (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E u h) (mem : Γ ⊢[PRAAx] isBlockAlgMat E u m m h X)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p (readPrecision p X (m*h) j l) E u h L)
    (reading : Γ ⊢[PRAAx] basisReading p X m h u L j l U V r Y) :
    let k := readPrecision p X (m*h) j l
    let Q := pw p k
    let H := mul Q m m (m*h) U (evaluationMap p k m h L)
    let J := mul Q (m*h) m m (evaluationSection p k m h u) V
    Γ ⊢[PRAAx] clearedProjection p X (m*h) j l r Y m H J := by
  intro k Q H J
  have pos := readPrecision_pos (Γ := Γ) p X (m*h) j l
  have q := le_trans hp.andE₁ (le_base_pw pos)
  have sect := evaluation_section m hp pos row
  have iz := integralRect_clearMat p X (m*h) (m*h) hp
  have stable := evaluation_stable hp alg row iz
    (isBlockAlgMat_scale (clearMatScale p X (m*h) (m*h)) mem)
  have ev := evaluated_eq hp row iz
  have read := reading.andE₂
  ipra_rw [ev] at read using [subst_mul]
  exact .andI (mul_lt _ _ _ _ _ (le_trans Common.one_le_two q))
    (.andI (section_compose q sect reading.andE₁)
      (compression_transport r q (localPack_lt _ _ _ _ hp) sect stable read))

#print axioms evaluation_projection

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierIntegralTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierShiftMatrix

/-! The cleared Fourier coordinate is the negative shifted trace
of the exact integral representative, in the original quadratic basis. -/

set_option autoImplicit false
set_option maxHeartbeats 290000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicRowsIntegerScalars (integer_add integer_multiply)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalArithmetic (negative negative_guard)
open RationalGaussianEmbedding (embed embed_congr embed_negative)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_unit_denominator)
open RationalSignedCommonDenominator (represented_normalize)
open RationalSupMetric (denominatorOf)
open TerminalVacuumCyclotomicMultiplicationTrace (matrixTrace)
open TerminalVacuumCyclotomicOrbit (rows)
open TerminalVacuumFourierShiftRows (sourceData torsionDenominator)
open TerminalVacuumFourierTorsionCoordinate (integralBasis integerTrace specialize cleared_torsion)
open TerminalVacuumFrameSignedTrace (traceNumerator)
open TerminalVacuumQuadraticCoordinate (matrixValue)
open TerminalVacuumQuadraticTraceScale (trace betaTrace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarCoordinate (s : Bool) (P k x : PTm n) := normalize (integerTrace s P k (phi P) x) one

def shiftedTrace (s : Bool) (P k x : PTm n) :=
  matrixTrace (rows (TerminalVacuumFourierIntegralRepresentative.table s P x) P (monus P k)) P

def clearedCoordinate (P k w x : PTm n) :=
  qadd (qnegative (shiftedTrace false P k x)) (qmul w (qnegative (shiftedTrace true P k x)))

private theorem negative_unit (a : ZT n) :
    Γ ⊢[PRAAx] qnegative (embed (normalize a one)) ≐ embed (normalize (-a) one) := by
  let v := normalize a one
  have p := RationalRepresentations.represents_negative v a one (normalize_preserves_value (Γ := Γ) a one (le_refl one))
  have read := represented_normalize _ _ _ (le_refl one) (negative_guard v) p
  exact (embed_negative v).eqSymm.eqTrans (embed_congr read)

theorem negative_trace_read (s : Bool) (b k x : PTm n) (hk : Γ ⊢[PRAAx] le k (succ b)) :
    Γ ⊢[PRAAx] qnegative (shiftedTrace s (succ b) k x) ≐ embed (scalarCoordinate s (succ b) k x) :=
  (MetricTactics.qnegative_congr (TerminalVacuumFourierIntegralTrace.matrix_signed_trace s b x k hk)).eqTrans
    (negative_unit _)

/-- Both quadratic trace tests hold on the literal signed coordinates
returned after the original common torsion normalization. -/
theorem quadratic_tests (d P k x : PTm n) :
    let a := scalarCoordinate false P k x
    let b := scalarCoordinate true P k x
    Γ ⊢[PRAAx] (denominatorOf (trace a b) ≐ one) ⋏ (denominatorOf (betaTrace (half d) a b) ≐ one) := by
  intro a b
  have ha : Γ ⊢[PRAAx] denominatorOf a ≐ one := normalize_unit_denominator _
  have hb : Γ ⊢[PRAAx] denominatorOf b ≐ one := normalize_unit_denominator _
  exact .andI (integer_add _ _ (integer_multiply _ _ (normalize_unit_denominator _) ha) hb)
    (integer_add _ _ ha (integer_multiply _ _ (normalize_unit_denominator _) hb))

/-- At the original translate and phase, clearing M·P³ sends the
rational matrix coordinate to the actual integral representative traces. -/
theorem cleared_original (d p b M X G Z j k : PTm n) (hM : Γ ⊢[PRAAx] le one M)
    (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    let x := sourceData M P X G Z j
    let w := integralBasis d p
    Γ ⊢[PRAAx] qmul (naturalPoint (torsionDenominator M P))
      (matrixValue (TerminalVacuumFourierShiftMatrix.table false P x)
        (TerminalVacuumFourierShiftMatrix.table true P x) P k w) ≐ clearedCoordinate P k w x := by
  intro P x w
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  have current := TerminalVacuumFourierShiftMatrix.matrix_coordinate b k w x hk
  have clear := cleared_torsion d p M P X G Z j k hM hP
  have read := qadd_congr (negative_trace_read false b k x hk)
    (qmul_congr (.eqRefl w) (negative_trace_read true b k x hk))
  exact (qmul_congr (.eqRefl _) current.eqSymm).eqTrans (clear.eqTrans read.eqSymm)

#print axioms quadratic_tests
#print axioms cleared_original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralCoordinate

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierIntegralRepresentative
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicIntegralTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticCoordinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicAffineRows

/-! The actual signed Fourier numerator and the integral companion
table return the same shifted trace on the chosen representative. -/

set_option autoImplicit false
set_option maxHeartbeats 375000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (represents subst_represents)
open RationalGaussianEmbedding (embed_congr)
open RationalGaussianRealPart (embedBody)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalVacuumCyclotomicAffineRows (embedded_entry)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients degree)
open TerminalVacuumCyclotomicEvaluation (coeffBody coefficient_at)
open TerminalVacuumCyclotomicMultiplicationTrace (matrixTrace)
open TerminalVacuumCyclotomicOrbit (rows)
open TerminalVacuumFourierIntegralRepresentative (table subst_table table_shape table_integer
  coefficientBody coefficient_body_at)
open TerminalVacuumFourierShiftRows (powerRow signedBody sourceData)
open TerminalVacuumFrameSignedTrace (traceNumerator trace_normalize)
open TerminalVacuumQuadraticCoordinate (coeffDatum subst_coeffDatum)
open TerminalVacuumRamanujanDenominators (integralMoments)
open TerminalVacuumZetaCoordinate (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_read (s : Bool) (P x i : PTm n) (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] inst2 coeffBody i (coeffDatum (table s P x) P) ≐ inst2 (embedBody (coefficientBody s)) i x := by
  let G := table s P x
  let k := powerRow P i
  have degreePositive := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP)
  have inside : Γ ⊢[PRAAx] lt k (phi P) :=
    lt_congr (.eqRefl _) degreePositive.eqSymm (Order.lt_succ_of_le (Common.monus_le_self _ _))
  have reverse := Common.monus_monus_of_le (Order.le_of_lt_succ (lt_congr (.eqRefl _) degreePositive hi))
  have same : Γ ⊢[PRAAx] normalize ((signedBody s).val (powerRow P k) x) one ≐
      normalize ((signedBody s).val i x) one := by
    simpa only [k,powerRow,coefficient_body_at] using congrInst2 (coefficientBody s) reverse (.eqRefl x)
  have read := (TerminalVacuumFourierIntegralRepresentative.coefficient_at s P x k hP inside).eqTrans same
  have eq := (coefficient_at (coefficients G P) (degree P) i).eqTrans
    ((embedded_entry G (phi P) k inside).eqTrans (embed_congr read))
  have rhs : inst2 (embedBody (coefficientBody s)) i x =
      RationalGaussianEmbedding.embed (inst2 (coefficientBody s) i x) := by
    simp only [embedBody,inst2,RationalGaussianEmbedding.subst_embed]
  rw [rhs,coefficient_body_at]
  exact eq

private theorem numerator_read (s : Bool) (P x k : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] numerator coeffBody P k (phi P) (coeffDatum (table s P x) P) ≐
      numerator (embedBody (coefficientBody s)) P k (phi P) x := by
  unfold numerator
  ipra_qsum_congr [hi] with [hP] using [TerminalVacuumZetaCoordinate.subst_data,subst_table,subst_coeffDatum,phi,subst_ap2,one]
  ipra_scope i sh Δ
  have expose (f : PTm 2) (y : PTm (n+1)) :
      Δ ⊢[PRAAx] inst2 (TerminalVacuumZetaCoordinate.exactBody f) i (TerminalVacuumZetaCoordinate.data (sh P) (sh k) y) ≐
        qmul (inst2 f i y) (TerminalVacuumZetaCoordinate.arithmetic (sh P) (sh k) i) := by
    ipra_eval [TerminalVacuumZetaCoordinate.exactBody,TerminalVacuumZetaCoordinate.data,TerminalVacuumZetaCoordinate.subst_arithmetic]
    exact qmul_congr (congrInst2 f (.eqRefl _) (snd_pair _ _)) (.eqRefl _)
  exact (expose coeffBody (coeffDatum (table s (sh P) (sh x)) (sh P))).eqTrans
    ((qmul_congr (coefficient_read s (sh P) (sh x) i hP hi) (.eqRefl _)).eqTrans
      (expose (embedBody (coefficientBody s)) (sh x)).eqSymm)

/-- The computed multiplication trace is the very same signed trace
numerator used in the original torsion denominator theorem. -/
theorem matrix_signed_trace (s : Bool) (b x k : PTm n) (hk : Γ ⊢[PRAAx] le k (succ b)) :
    let P := succ b
    Γ ⊢[PRAAx] matrixTrace (rows (table s P x) P (monus P k)) P ≐
      RationalGaussianEmbedding.embed (normalize (traceNumerator (signedBody s) P k (phi P) x) one) := by
  intro P
  let f := coefficientBody s
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  have rep : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (phi P)) ⟶
      represents (inst2 f (var 0) (Syn.shift x)) ((signedBody s).val (var 0) (Syn.shift x)) (Syn.shift (one : PTm n))) := by
    ipra_enter [_hi] using [f,subst_represents,phi,subst_ap2,one]
    exact normalize_preserves_value _ _ (le_refl one)
  have fold := TerminalVacuumFrameCoordinateDenominator.numerator_read (Γ := Γ) f P k (phi P) x
  have exactSum := trace_normalize f (signedBody s) P k (phi P) x x one (le_refl _) rep
  exact (TerminalVacuumCyclotomicOriginalCoordinate.numerator_eq b (table s P x) k (table_shape s P x hP) hk).eqTrans
    ((numerator_read s P x k hP).eqTrans (fold.eqTrans (embed_congr exactSum)))

/-- The representative from the actual chosen translate supplies
the complete integral shifted-moment tests, with no extra trace premises. -/
theorem selected_moments (s : Bool) (b M X G Z j : PTm n) :
    let P := succ b
    let x := sourceData M P X G Z j
    Γ ⊢[PRAAx] integralMoments coeffBody P (succ (degree P)) (coeffDatum (table s P x) P) := by
  intro P x
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ b
  exact TerminalVacuumCyclotomicIntegralTrace.moments_integral b (table s P x)
    (table_shape s P x hP) (table_integer s P x hP)

#print axioms matrix_signed_trace
#print axioms selected_moments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierIntegralTrace

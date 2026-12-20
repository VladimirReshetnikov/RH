import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierShiftRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumZetaCoordinateLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryGaussRows
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction

/-! Assemble the two exact trace numerators in the original CM
integer basis (1, (1+√(-d))/2). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierTorsionCoordinate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open RationalArithmetic (multiply represents)
open RationalGaussianEmbedding (embed embed_multiply)
open RationalGaussianRealPart (embedBody)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open RationalSignedCommonDenominator (represented_normalize)
open TerminalVacuumFourierShiftRows (sourceData rationalBody signedBody coordinate_at_translate torsionDenominator)
open TerminalVacuumFrameSignedTrace (traceNumerator)
open TerminalVacuumZetaCoordinate (coordinate)
open TerminalVacuumZetaCoordinateLinear (combine coordinate_linear)
open TwistThetaOrdinaryGaussRows (gaussSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def integralBasis (d p : PTm n) := qmul (radiusPoint one two) (qadd qone (gaussSum d p))

def exactCoordinate (P k N w x : PTm n) :=
  coordinate (combine (embedBody (rationalBody false)) (embedBody (rationalBody true))) P k N
    (TerminalVacuumZetaCoordinateLinear.data w x x)

def integerTrace (s : Bool) (P k N x : PTm n) : ZT n := -(traceNumerator (signedBody s) P k N x)

def specialize (P k N w x D : PTm n) :=
  qadd (embed (normalize (integerTrace false P k N x) D))
    (qmul w (embed (normalize (integerTrace true P k N x) D)))

private theorem scale_normalized (D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (naturalPoint D) (embed (normalize a D)) ≐ embed (normalize a one) := by
  let u := fraction D one
  let v := normalize a D
  have ru : Γ ⊢[PRAAx] represents u (ZT.ofNat D) one := normalize_preserves_value _ _ (le_refl one)
  have rv : Γ ⊢[PRAAx] represents v a D := normalize_preserves_value _ _ hD
  have original := represents_multiply u v _ _ one D ru rv
  have hproduct : Γ ⊢[PRAAx] represents (multiply u v) a one := by
    apply DiophantineNumberTheory.MinkowskiCenters.integer_cancel D _ _ hD
    ipra_lc [represents] ZT.toZ_eq original
  have read := represented_normalize _ _ _ (le_refl one) (RationalArithmetic.multiply_guard u v) hproduct
  exact (qmul_congr (GaussianNaturalFraction.fraction_embedding D one (le_refl one)).eqSymm (.eqRefl _)).eqTrans
    ((embed_multiply u v).eqSymm.eqTrans (RationalGaussianEmbedding.embed_congr read))

/-- Both coordinates of the stored translate can share the same
computed denominator in the actual power-frame value. -/
theorem torsion_at_translate (M P X G Z j k w : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    Γ ⊢[PRAAx] exactCoordinate P k (phi P) w x ≐
      specialize P k (phi P) w x (torsionDenominator M P) := by
  intro x
  have e₀ := coordinate_at_translate false M P X G Z j k (phi P) hM hP
  have e₁ := coordinate_at_translate true M P X G Z j k (phi P) hM hP
  exact (coordinate_linear _ _ P k (phi P) w x x).eqTrans (qadd_congr e₀ (qmul_congr (.eqRefl _) e₁))

/-- Clearing M·P³ returns the two computed signed integers in
the CM integer basis used by the original torsion argument. -/
theorem cleared_torsion (d p M P X G Z j k : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hP : Γ ⊢[PRAAx] le one P) :
    let x := sourceData M P X G Z j
    let w := integralBasis d p
    Γ ⊢[PRAAx] qmul (naturalPoint (torsionDenominator M P))
      (exactCoordinate P k (phi P) w x) ≐ specialize P k (phi P) w x one := by
  intro x w
  let D := torsionDenominator M P
  let N := phi P
  let u := embed (normalize (integerTrace false P k N x) D)
  let v := embed (normalize (integerTrace true P k N x) D)
  have hD : Γ ⊢[PRAAx] le one D :=
    Common.one_le_mul _ _ (TerminalVacuumFourierShiftDenominator.denominator_positive M P hM hP) hP
  have e := torsion_at_translate M P X G Z j k w hM hP
  have distribute : Γ ⊢[PRAAx] qmul (naturalPoint D) (qadd u (qmul w v)) ≐
      qadd (qmul (naturalPoint D) u) (qmul w (qmul (naturalPoint D) v)) := by
    ipra_gauss_eq
  exact (qmul_congr (.eqRefl _) e).eqTrans
    (distribute.eqTrans (qadd_congr (scale_normalized D _ hD) (qmul_congr (.eqRefl _) (scale_normalized D _ hD))))

#print axioms torsion_at_translate
#print axioms cleared_torsion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierTorsionCoordinate

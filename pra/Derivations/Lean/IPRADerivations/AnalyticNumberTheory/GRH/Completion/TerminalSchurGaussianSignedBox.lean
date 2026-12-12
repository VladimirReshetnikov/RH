import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianComplexMass

/-! The actual normalized mass observation reads as a single finite sum
over signed grid words, at its own computed mesh and density clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedBox

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (tupleSum)
open TerminalSchurGaussianComplexMass (boxF data densityF densityPoint componentClock)
open TerminalSchurGaussianSignedGrid (signedTensorBody)
open TerminalSchurGaussianTensorGrid (axisData)
open TerminalSchurGaussianTensorMass (axisF axisPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The normalized observation retains exactly one independently chosen
sign per real coordinate, without changing any sampling precision. -/
theorem sample_at (a b D x p : PTm n) :
    let j := componentClock a b D x p
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let k := GaussianEvenMomentWholeLine.clock u
    let c := a*a
    let d := b*b
    let M := GaussianEvenMomentWholeLine.count k zero c d
    let C := GaussianEvenMomentWholeLine.span k zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator k zero c d
    let q := GaussianEvenMomentWholeLine.query k zero c d
    Γ ⊢[PRAAx] ap2 boxF p (data a b D x) ≐
      qmul (tupleSum signedTensorBody (two*M) (two*D)
        (TerminalSchurGaussianSignedGrid.data M (axisData q M one C E c d)))
        (power (ap2 densityF j (densityPoint x)) D) := by
  intro j u k c d M C E q
  have hM : Γ ⊢[PRAAx] le one M := GaussianCompactRiemannName.mesh_positive _ _ _
  have base := TerminalSchurGaussianComplexMass.sample_at (Γ := Γ) a b D x p
  exact base.eqTrans (qmul_congr (TerminalSchurGaussianSignedGrid.tensor q M one C E c d (two*D) hM).eqSymm (.eqRefl _))

#print axioms sample_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedBox

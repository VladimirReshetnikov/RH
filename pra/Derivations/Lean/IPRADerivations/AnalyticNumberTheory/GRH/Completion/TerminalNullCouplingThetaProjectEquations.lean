import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelForward
import IPRADerivations.Algebra.FiniteSeries.ProjectedEquations

/-! Reduce the parameter and exponent equations through the parameter ideal, including the exceptional quadratic term. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open MonicProjection (lowZero subst_lowZero)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Algebra.FiniteSeries (project_normalized)

theorem project_parameter (p Q D I R S s U N Y m W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] Y ≐ jetAdd Q D N
      (jetAdd Q D N (indeterminateJet Q D R S N) (jetPower Q D R S N Y m))
      (jetAct Q D R S N (generatorPower Q D R S I) W)) :
    let y := projectJet p I N Y
    Γ ⊢[PRAAx] y ≐ jetAdd p I N (indeterminateJet p I zero s N) (jetPower p I zero s N y m) := by
  have hom := projection_hom p Q D I R S s hp hQ hd hi hD hR low
  have kill := MonicCoefficients.project_generator_power p Q D I R S U hp hQ hd hD big hR root
  exact projected_parameter (le_trans Common.one_le_two hp) hom kill N Y m W eq

theorem project_inert_equation (p Q D I R S s U N Y L A W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd Q D N (jetAct Q D R S N L (jetPower Q D R S N Y (succ p)))
      (jetAct Q D R S N (generatorPower Q D R S I) W)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ jetAct p I zero s N (scalarVector p I one L)
      (jetPower p I zero s N (projectJet p I N Y) (succ p)) := by
  have hom := projection_hom p Q D I R S s hp hQ hd hi hD hR low
  have kill := MonicCoefficients.project_generator_power p Q D I R S U hp hQ hd hD big hR root
  exact projected_scaled_power (le_trans Common.one_le_two hp) hom kill N Y L A W (succ p) eq

theorem project_ramified_equation (p Q D I R S s U N Y L A W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] doubleAt Q D N A
      (jetAdd Q D N (jetAct Q D R S N L (jetMul Q D R S N Y Y))
        (jetAct Q D R S N (generatorPower Q D R S I) W)) two) :
    let y := projectJet p I N Y
    Γ ⊢[PRAAx] doubleAt p I N (projectJet p I N A)
      (jetAct p I zero s N (scalarVector p I one L) (jetMul p I zero s N y y)) two := by
  have hom := projection_hom p Q D I R S s hp hQ hd hi hD hR low
  have kill := MonicCoefficients.project_generator_power p Q D I R S U hp hQ hd hD big hR root
  exact projected_double_square (le_trans Common.one_le_two hp) hom kill N Y L A W two eq

#print axioms project_parameter
#print axioms project_inert_equation
#print axioms project_ramified_equation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

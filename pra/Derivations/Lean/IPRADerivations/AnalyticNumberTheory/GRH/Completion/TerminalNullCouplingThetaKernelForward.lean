import IPRADerivations.Algebra.FiniteSeries.ProjectedKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectHom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelPower

/-! The quotient map annihilates every parameter multiple. This is the converse of the explicit lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueAdd (sumVector subst_sumVector)
open MonicProjection (lowZero subst_lowZero)
open TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_multiple (p Q D I R S U H : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U) :
    Γ ⊢[PRAAx] scalarVector p I one (monicMul Q D R S (generatorPower Q D R S I) H) ≐
      digitRows p I zero := by
  have hom := projection_hom p Q D I R S zero hp hQ hd hi hD hR low
  have kill := MonicCoefficients.project_generator_power p Q D I R S U hp hQ hd hD big hR root
  exact (project_body _ _ _).eqSymm.eqTrans (map_kernel_product _ _ _ _ _ _ _ _ _ _ _ H hom kill)

theorem project_difference (p Q D I R S U A B E : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] A ≐ sumVector Q D B (monicMul Q D R S (generatorPower Q D R S I) E)) :
    Γ ⊢[PRAAx] scalarVector p I one A ≐ scalarVector p I one B := by
  have hom := projection_hom p Q D I R S zero hp hQ hd hi hD hR low
  have kill := MonicCoefficients.project_generator_power p Q D I R S U hp hQ hd hD big hR root
  exact projected_difference _ _ _ _ _ _ _ _ _ A B E (le_trans Common.one_le_two hp) hom kill eq

theorem project_kernel_jet (p Q D I R S U N A B E : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] le one I) (hD : Γ ⊢[PRAAx] le I D) (big : Γ ⊢[PRAAx] le two D)
    (hR : Γ ⊢[PRAAx] lt R (pw Q D)) (low : Γ ⊢[PRAAx] lowZero p Q I R)
    (root : Γ ⊢[PRAAx] generatorPower Q D R S D ≐ scalarVector Q D p U)
    (eq : Γ ⊢[PRAAx] A ≐ jetAdd Q D N B (jetAct Q D R S N (generatorPower Q D R S I) E)) :
    Γ ⊢[PRAAx] projectJet p I N A ≐ projectJet p I N B := by
  have hom := projection_hom p Q D I R S zero hp hQ hd hi hD hR low
  have kill := MonicCoefficients.project_generator_power p Q D I R S U hp hQ hd hD big hR root
  exact projected_kernel_jet _ _ _ _ _ _ _ _ _ N A B E (le_trans Common.one_le_two hp) hom kill eq

#print axioms project_multiple
#print axioms project_difference
#print axioms project_kernel_jet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

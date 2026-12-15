import IPRADerivations.Algebra.FiniteSeries.NegativePowerRoutes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPrimitiveLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierRoutes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldProjection

/-! Use the actual group of unit labels and the signed power permutations.

The network template supplies the edge exponents and the data for
the individual sites. Only the site count and the two permutation
arrays are replaced. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ModularArithmetic (frameInverse subst_frameInverse period_of_square)
open WordField (paddedDegree subst_paddedDegree)
open Totient (phi)
open ReducedResidues (forwardTable inverseTable partner_labels partner_permutations distinct_labels)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cyclotomicNetwork (a : FamilyNetwork n) (H : PTm n) : FamilyNetwork n :=
  { a with
    Q := phi H
    forward := forwardTable a.p H a.edges a.r
    inverse := inverseTable a.p H a.edges a.r }

theorem cyclotomic_routes (a : FamilyNetwork n) (H c B : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (sq : Γ ⊢[PRAAx] H*c ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd a.p B)) :
    let z := cyclotomicNetwork a H
    Γ ⊢[PRAAx] z.permutation ⋏ distinctResidues H z.Q (TerminalVacuumCyclotomicPrimitiveLabels.labels H) ⋏
      labelRoutes z.p H z.Q (TerminalVacuumCyclotomicPrimitiveLabels.labels H) z.edges z.forward z.r := by
  have period := period_of_square _ _ _ _ hp sq hB
  exact .andI (partner_permutations _ _ _ _ period.andE₁ hp period.andE₂)
    (.andI (distinct_labels _ period.andE₁) (partner_labels _ _ _ _ period.andE₁ hp period.andE₂))

/-- All scalar identities are now computed from the period, the
repetitions and the two invertible denominators. -/
theorem cyclotomic_resolution (a : FamilyNetwork n) (I T H b c B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hi : Γ ⊢[PRAAx] le one I)
    (sq : Γ ⊢[PRAAx] H*c ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd a.p B)) (hk : Γ ⊢[PRAAx] neg (dvd a.p k)) :
    let z := cyclotomicNetwork a H
    let F := paddedDegree z.p H I
    let M := fieldForms z.p I T H z.Q b z.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) B k
    Γ ⊢[PRAAx] le I F ⋏ gramRoutes z.p F (polynomial z.p F) T z.Q b z.m z.edges z.forward z.r
      M (fourierWeights H b z.m (c*(k*k))) ((b*z.m)*H) := by
  intro z F M
  have sites := cyclotomic_routes a H c B hp sq hB
  exact field_routes z.p I T H z.Q b z.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) z.edges z.forward z.inverse z.r c B k hp hi
    sites.andE₂.andE₁ sites.andE₂.andE₂ sq hB hk sites.andE₁

#print axioms cyclotomic_routes
#print axioms cyclotomic_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

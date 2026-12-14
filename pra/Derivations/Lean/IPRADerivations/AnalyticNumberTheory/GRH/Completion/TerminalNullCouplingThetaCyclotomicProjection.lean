import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclotomicSites

/-! Source projection for the cyclotomic network.

After the parameter presentation and denominator checks the
individual form equations are the remaining local series input.
The site permutations, labels and root data are computed. -/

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
open TerminalVacuumCyclotomicPrimitiveLabels (labels)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cyclotomicInputs (f : PTm 2) (a : FamilyNetwork n)
    (H b D I d T Λ B k x : PTm n) :=
  let z := cyclotomicNetwork a H
  let F := paddedDegree z.p H I
  let M := fieldForms z.p I T H z.Q b z.m (TerminalVacuumCyclotomicPrimitiveLabels.labels H) B k
  shrinkInputs f (pw z.p (d+d)) D z.p I F (polynomial z.p F) T d (volume z.Q b z.m)
    z.edges Λ z.r M ((b*z.m)*H) x

theorem cyclotomic_equations (f : PTm 2) (a : FamilyNetwork n)
    (H b D I d R S U V T Λ c B k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (sq : Γ ⊢[PRAAx] H*c ≐ B*B)
    (hB : Γ ⊢[PRAAx] neg (dvd a.p B)) (hk : Γ ⊢[PRAAx] neg (dvd a.p k))
    (packet : Γ ⊢[PRAAx] parameterPacket (pw a.p (d+d)) a.p D I R S U V)
    (inputs : Γ ⊢[PRAAx] cyclotomicInputs f a H b D I d T Λ B k x) :
    let z := cyclotomicNetwork a H
    Γ ⊢[PRAAx] fieldEquations f z b D I d R S U V T Λ H
      (TerminalVacuumCyclotomicPrimitiveLabels.labels H) c B k x := by
  have sites := cyclotomic_routes a H c B hp sq hB
  exact .andI packet (.andI sites.andE₂.andE₁ (.andI sites.andE₂.andE₂
    (.andI sq (.andI hB (.andI hk inputs)))))

theorem projection_of_cyclotomic (f : PTm 2) (a : FamilyNetwork n)
    (H b D I d R S U V T Λ c B k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (sq : Γ ⊢[PRAAx] H*c ≐ B*B)
    (hB : Γ ⊢[PRAAx] neg (dvd a.p B)) (hk : Γ ⊢[PRAAx] neg (dvd a.p k))
    (packet : Γ ⊢[PRAAx] parameterPacket (pw a.p (d+d)) a.p D I R S U V)
    (inputs : Γ ⊢[PRAAx] cyclotomicInputs f a H b D I d T Λ B k x) :
    let z := cyclotomicNetwork a H
    Γ ⊢[PRAAx] networkProjection z b D I d R S U V Λ (fieldExponent f z b D d H c k x) := by
  have sites := cyclotomic_routes a H c B hp sq hB
  have data := cyclotomic_equations f a H b D I d R S U V T Λ c B k x hp sq hB hk packet inputs
  exact projection_of_field f (cyclotomicNetwork a H) b D I d R S U V T Λ H _ c B k x hp sites.andE₁ data

#print axioms cyclotomic_equations
#print axioms projection_of_cyclotomic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

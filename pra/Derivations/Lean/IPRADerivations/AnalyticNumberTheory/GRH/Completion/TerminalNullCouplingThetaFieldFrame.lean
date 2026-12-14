import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFieldRoot
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.PaddedDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFourierProjection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FramePeriod

/-! Choose a field, a root and a normalized frame from the network labels.

The field width is a positive multiple of the order of p modulo H.
The frame bound supplies the positivity and coprimality of H. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem field_frame (p I S H Q K E A r c B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one I)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K) (labels : Γ ⊢[PRAAx] labelRoutes p H Q K E A r)
    (sq : Γ ⊢[PRAAx] H*c ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd p B)) (hk : Γ ⊢[PRAAx] neg (dvd p k)) :
    let F := paddedDegree p H I
    Γ ⊢[PRAAx] le I F ⋏ fourierData p F (polynomial p F) S (fieldRoot p F S H) H Q K E A r c B k := by
  intro F
  have period := period_of_square _ _ _ _ hp sq hB
  have deg := WordField.padded_degree_of_unit hp period.andE₁ period.andE₂ hi
  have root := field_root p F S H hp (le_trans hi deg.andE₁) period.andE₁ deg.andE₂
  exact .andI deg.andE₁ (.andI period.andE₁ (.andI root
    (.andI inj (.andI labels (.andI sq (.andI hB hk))))))

/-- The matrix only depends on the labels, dimensions, denominator and
chosen auxiliary packet parameter. The irreducible and root are computed. -/
def fieldForms (p I S H Q b m K B k : PTm n) :=
  let F := paddedDegree p H I
  fourierForms p F (polynomial p F) S (fieldRoot p F S H) H Q b m K (frameInverse p B k)
ipra_subst fieldForms [subst_paddedDegree,subst_fourierForms,subst_polynomial,subst_fieldRoot,subst_frameInverse]

theorem field_routes (p I S H Q b m K E A J r c B k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] le one I)
    (inj : Γ ⊢[PRAAx] distinctResidues H Q K) (labels : Γ ⊢[PRAAx] labelRoutes p H Q K E A r)
    (sq : Γ ⊢[PRAAx] H*c ≐ B*B) (hB : Γ ⊢[PRAAx] neg (dvd p B)) (hk : Γ ⊢[PRAAx] neg (dvd p k))
    (perm : Γ ⊢[PRAAx] routes A J Q r) :
    let F := paddedDegree p H I
    Γ ⊢[PRAAx] le I F ⋏ gramRoutes p F (polynomial p F) S Q b m E A r
      (fieldForms p I S H Q b m K B k) (fourierWeights H b m (c*(k*k))) ((b*m)*H) := by
  intro F
  have info := field_frame p I S H Q K E A r c B k hp hi inj labels sq hB hk
  exact .andI info.andE₁ (fourier_resolution p F _ S _ H Q b m K E A J r c B k
    hp (le_trans hi info.andE₁) (field_fits _ _ hp) perm info.andE₂)

#print axioms field_frame
#print axioms field_routes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

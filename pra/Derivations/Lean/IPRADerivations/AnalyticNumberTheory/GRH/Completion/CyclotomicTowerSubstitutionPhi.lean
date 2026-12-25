import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.SparseEulerRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitutionSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CoprimeStagesProducts

/-! For the actual cyclotomic program, a tower factorization and the
degree formula suffice to divide every Euler row by r over the integers.
The quotient is computed independently of the factorization witness. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalSyntheticBounds (natCode)
open RationalSupMetric (denominatorOf)
open RationalArithmetic (multiply)
open CyclotomicRowsConstantBridge (monic_list_lead monic_list_length)
open CyclotomicRowsEulerRows (eulerRows)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree cyclotomic_row_shape cyclotomic_row_integer)
open CoprimeStagesProducts (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phiQuotient (d r i : PTm n) :=
  rowQuotient (cyclotomicRow (r*d)) (cyclotomicDegree (r*d)) (cyclotomicDegree d) r i

ipra_subst phiQuotient

theorem phi_quotient_integer (d r i : PTm n) (hi : Γ ⊢[PRAAx] le i (cyclotomicDegree (r*d))) :
    Γ ⊢[PRAAx] denominatorOf (phiQuotient d r i) ≐ one :=
  row_quotient_integer _ _ _ _ _ (cyclotomic_row_shape _) (cyclotomic_row_integer _) hi

variable (d r C c : PTm n) (hr : Γ ⊢[PRAAx] le one r)
  (hd : Γ ⊢[PRAAx] cyclotomicDegree (r*d) ≐ r * cyclotomicDegree d)
  (hC : Γ ⊢[PRAAx] length C ≐ succ c)
  (factor : Γ ⊢[PRAAx] factors (phi (r*d)) (compose (phi d) r) C)

include hr hd hC factor

theorem phi_zero (i : PTm n) (hi : Γ ⊢[PRAAx] le i (cyclotomicDegree (r*d)))
    (off : Γ ⊢[PRAAx] neg (rem i r ≐ zero)) :
    Γ ⊢[PRAAx] recode (entry (phi (r*d)) i) ≐ qzero :=
  factor_zero (phi (r*d)) (phi d) C r (cyclotomicDegree d) c
    ((monic_list_length (cyclotomicRow (r*d)) _).eqTrans (congrSucc hd))
    (monic_list_lead _ _) (monic_list_length _ _) (monic_list_lead _ _) hr hC factor i
    (le_congr (.eqRefl _) hd hi) off

theorem phi_multiple (k : PTm n) (hk : Γ ⊢[PRAAx] le k (cyclotomicDegree d)) :
    Γ ⊢[PRAAx] recode (entry (phi (r*d)) (k*r)) ≐ recode (entry (phi d) k) :=
  factor_multiple (phi (r*d)) (phi d) C r (cyclotomicDegree d) c
    ((monic_list_length (cyclotomicRow (r*d)) _).eqTrans (congrSucc hd))
    (monic_list_lead _ _) (monic_list_length _ _) (monic_list_lead _ _) hr hC factor k hk

theorem phi_row_multiple (i : PTm n) (hi : Γ ⊢[PRAAx] le i (cyclotomicDegree (r*d))) :
    Γ ⊢[PRAAx] entry (entry (eulerRows (cyclotomicRow (r*d)) (cyclotomicDegree (r*d))) i) zero ≐
      multiply (natCode r) (phiQuotient d r i) :=
  row_multiple _ _ _ _ _ (cyclotomic_row_shape _) hd hr hi
    (.impI (phi_zero d r C c hr.wk hd.wk hC.wk factor.wk i hi.wk Prf.hyp0))

#print axioms phi_quotient_integer
#print axioms phi_zero
#print axioms phi_multiple
#print axioms phi_row_multiple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTowerSubstitution

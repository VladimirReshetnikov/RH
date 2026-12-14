import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaVelocityResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingVectorQuotient
import IPRADerivations.Algebra.FiniteSeries.ClassZeroInverse

/-! # The exceptional coefficient in the reciprocal velocity

Project the two boundary terms of the reciprocal identity in all
coordinates. A vanishing residue supplies a digitwise quotient
even if the initial representative was unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
open LeanProofs.IPRA.Foundations.ChineseRemainder (gcd_pos)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalJetExponential (inertDegree inert_square)
open TerminalRowMultiplicity (digitRows)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (subst_digitRows)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_digit_quotient (q p D A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p)
    (van : Γ ⊢[PRAAx] scalarVector p D one A ≐ digitRows p D zero) :
    Γ ⊢[PRAAx] scalarVector q D p (quotientVector p D A) ≐ scalarVector q D one A := by
  refine packed_vectors_eq_of_entries D _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hi] with [hp,van] using [subst_scalarVector,subst_quotientVector,subst_digitRows]
  ipra_scope i sh Δ shifting [p,D,A]
  have div := (project_at p' D' A' i hi).eqSymm.eqTrans ((entry_congr van (.eqRefl i)).eqTrans
    (zero_coordinates_at _ _ _ (packed_zero_coordinates p' D') hi))
  have e := eq_of_dvd' (Common.pos_of_one_le hp) div
  refine (scalar_vector_at _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (project_at _ _ _ _ hi).eqSymm)
  exact congrAp2 remF ((congrMul (.eqRefl _) (quotient_vector_at _ _ _ _ hi)).eqTrans e.eqSymm)
    (.eqRefl _)

theorem inverse_digit_residue (q p D R S N I B W : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le two q)
    (div : Γ ⊢[PRAAx] dvd p q) (hD : Γ ⊢[PRAAx] le one D)
    (hR : Γ ⊢[PRAAx] lt R (pw q D))
    (hI : Γ ⊢[PRAAx] le one I) (live : Γ ⊢[PRAAx] lt I N)
    (supp : Γ ⊢[PRAAx] congruenceSupport q D N I zero B)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit q D R S)
    (hW : Γ ⊢[PRAAx] entry W zero ≐ coeffUnit q D R S)
    (inv : Γ ⊢[PRAAx] jetMul q D R S N W B ≐ jetUnit q D R S N)
    (z : Γ ⊢[PRAAx] scalarVector p D one (entry B I) ≐ digitRows p D zero) :
    Γ ⊢[PRAAx] scalarVector p D one (entry W I) ≐ digitRows p D zero := by
  have pos := le_trans Common.one_le_two hq
  have e := class_zero_inverse q D R S N I B W pos hD hI live supp hB hW inv
    (fun A => monic_unit_action q D R S A hq hD hR)
  have pr := (project_scale p q D D one (entry W I) hp pos div (le_refl D)).eqSymm.eqTrans
    ((scalar_right_congr _ _ _ e).eqTrans
      (project_scale p q D D (pred q) (entry B I) hp pos div (le_refl D)))
  refine Prf.eqTrans ?_ (pr.eqTrans ((scalar_right_congr _ _ _ z).eqTrans (scalar_zero_vec _ _ _)))
  refine Prf.eqTrans ?_ (scalar_vector_multiply _ _ _ _ _ hp).eqSymm
  ipra_rw [one_mul] using [subst_scalarVector]

#print axioms exact_digit_quotient
#print axioms inverse_digit_residue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

import IPRADerivations.Algebra.QuadraticRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSignedAction
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.PowerReductionIntegral

/-! # Matrices of cyclotomic powers in the ascending power basis

The column at j reads the integral coordinates of Z^(k+j) from
the companion orbit. This works for arbitrary exponents, including
those beyond the first period. The second quadratic component is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
  (powers subst_powers get power_integer at_slot identity modulus)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMonicCyclicBasis (unitRows)
open GaussianPolynomialMonicCompanion (values_lookup)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot stage)
open GaussianRationalHorner (canonical_congr horner_canonical)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianSignedAction (read subst_read code)
open GaussianSignedScalar (signed_congr_parts signed_zero signed_one signed_balance)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (P i e : PTm n) : ZT n :=
  read (entry (powers P e) (slot (phi P) i))

ipra_subst coefficient [subst_read,subst_entry,subst_powers,subst_slot,phi]

theorem coefficient_code (P i e : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] entry (powers P e) (slot (phi P) i) ≐ code (coefficient P i e) := by
  have hs := slot_range _ _ hi
  have c := canonical_congr
    (values_lookup (stage (modulus P) (unitRows (phi P)) (phi P) zero zero e)
      (phi P) (embed scalarZero) _ hs)
    (horner_canonical _ _ _)
  exact (recode_eq _ c).eqSymm.eqTrans (get (power_integer e hp) hs)

theorem coefficient_delta (P i e : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (hi : Γ ⊢[PRAAx] lt i (phi P)) (he : Γ ⊢[PRAAx] lt e (phi P)) :
    Γ ⊢[PRAAx] ZT.eq (coefficient P i e) (ZT.ofNat (eqb i e)) := by
  have u := (coefficient_code P i e hp hi).eqSymm.eqTrans
    ((at_slot hi (lt_of_lt_of_le he (phi_le_self P))).eqSymm.eqTrans (identity hp hi he))
  apply signed_balance
  refine u.eqTrans ?_
  ipra_rcases eq_or_ne i e as h | h
  · exact (delta_equal _ _ h).eqTrans
      (signed_one.eqSymm.eqTrans (signed_congr_parts (eqb_of_eq h).eqSymm (.eqRefl _)))
  · exact (delta_unequal _ _ h).eqTrans
      (signed_zero.eqSymm.eqTrans (signed_congr_parts (eqb_of_ne h).eqSymm (.eqRefl _)))

def powerMatrix : QBody :=
  QBody.bundle (k := 2) ⟨coefficient (var 3) (var 1) (var 2+var 0),ZT.ofNat zero⟩

theorem power_matrix_at (P k i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm (powerMatrix.cell i j (pairT k P))
      ⟨coefficient P i (k+j),ZT.ofNat zero⟩ := by
  have h := QBody.bundle_at (Γ := Γ) (k := 2)
    ⟨coefficient (var 3) (var 1) (var 2+var 0),ZT.ofNat zero⟩ j ![i,k,P]
  simp only [subst_coefficient,PTm.subst_add,ZT.subst_ofNat,PTm.subst_zero] at h
  exact h

#print axioms coefficient_code
#print axioms coefficient_delta
#print axioms power_matrix_at

end LeanProofs.IPRA.Analysis.CyclotomicPowerMatrix

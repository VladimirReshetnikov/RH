import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetMatrices

/-! An integral inverse pair supplies a zero-cost starting frame.
Use the actual scalar determinant of the axis embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open GaussianScalarDeterminant (scalarDet)
open RationalDeterminantPrimeIntegral (integralMatrix inverseAgreement determinant_unit_of_integral_inverse)
open RationalScalarDeterminantGaussianEmbedding (determinant_axis determinant_real_part determinant_well_formed)
open GaussianRationalFiniteProduct (qprod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_price (p A B h : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralMatrix p A h) (hb : Γ ⊢[PRAAx] integralMatrix p B h)
    (inv : Γ ⊢[PRAAx] inverseAgreement A B h) :
    Γ ⊢[PRAAx] priced p (scalarDet (RationalRowSpanGaussianEmbedding.matrix A h h) h) zero := by
  have d := determinant_unit_of_integral_inverse p A B h hp ha hb inv
  have e := (determinant_real_part (Γ := Γ) A h).eqTrans
    (RationalNormalForm.normalize_fixed_point _ (determinant_well_formed _ _))
  refine .andI (.andI (determinant_axis _ _) ?_) ?_
  · ipra_rw [e] using [subst_nonzero]
    exact d.andE₁
  ipra_rw [e] using [subst_value]
  exact d.andE₂

def scales : PTm 2 := visibleNat (pw (fstT (var 1)) (entry (sndT (var 1)) (var 0)))

theorem scale_price (p u h : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] priced p (qprod scales h (pairT p u)) (weight u h) := by
  unfold weight
  refine priced_product scales weightBody p h (pairT p u) u hp ?_
  ipra_enter [_hi] with [hp] using [Fermat.subst_prime]
  rw [weight_at]
  refine priced_congr ?_ (.eqRefl _) (priced_power _ _ hp)
  ipra_eval [scales,subst_visibleNat,subst_entry]

#print axioms unit_price
#print axioms scale_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

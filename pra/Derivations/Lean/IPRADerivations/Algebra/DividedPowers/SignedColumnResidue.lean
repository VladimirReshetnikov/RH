import IPRADerivations.Algebra.DividedPowers.SignedParameter
import IPRADerivations.Algebra.DividedPowers.SignedThetaColumn
import IPRADerivations.Algebra.DividedPowers.SignedTaylorRows
import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegerAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.NaturalAgreement

/-! # Signed integer histories through the rational residue program

The normalized rational representative of a signed pair acts on the
unit by the same scalar as the direct difference. The equality applies
to any forcing term and to any integral multiple of the parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open Coefficients Cleared
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Analysis
open FiniteExponential (signedResidue)
open RationalPrimeDivisibility
open RationalDeterminantPrimeIntegral (integral_normalize)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_pair_image (p k F R S z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] scalarImage (pw p k) F R S (signedResidue p k z) ≐
      pairImage (pw p k) F R S z := by
  let a := LogarithmExponentialCoefficients.value z
  have e := agree_congr (.eqRefl _) (normalized_integer a).eqSymm (pair_agreement p k z hp)
  have v := scalar_residue p k _ hp (integral_normalize p one a hp (le_refl one)
    (ValuationMul.not_dvd_one hp.andE₁))
  have eq := residues hp (q_agree_embed hp (agree_chain hp e v))
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine coeff_scale_residue _ _ _ _ _ pos (eq.eqSymm.eqTrans ?_)
  unfold pairRepresentative
  ipra_rw [monus_succ _ zero,monus_zero] using [rem]

theorem signed_integer_column (b : ℕ) (p k F R S d C : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] signedTable p k F R S d (integerTheta b C d) ≐
      integerColumn b readT (pw p k) F R S d C := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp] using [subst_prime,subst_signedTable,subst_integerTheta,subst_integerColumn,pw]
  have live := Common.le_of_lt_succ hi
  refine (signed_table_at _ _ _ _ _ _ _ _ live).eqTrans ?_
  refine (signed_pair_image _ _ _ _ _ _ hp).eqTrans ?_
  exact (pair_image_congr _ _ _ _ (sequence_decode readT hi)).eqTrans
    (integer_column_at b readT _ _ _ _ _ _ _ live).eqSymm

def thetaParameter (m : ℕ) (h : PTm n) := pairNegativeMultiple (num m) h
omit [Coefficients] [ModularCoefficients] in
ipra_subst thetaParameter [subst_pairNegativeMultiple,num]

theorem signed_parameter (c : TableContext Γ) (m : ℕ) (p k h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k) :
    constantTable c (pairImage c.q c.F c.R c.S (thetaParameter m h)) =
      -((m : Carrier c) * tableScalar c (signedResidue p k h)) := by
  have e : tableScalar c (signedResidue p k h) =
      constantTable c (pairImage c.q c.F c.R c.S h) := by
    apply constant_table_congr
    rw [hq]
    exact signed_pair_image _ _ _ _ _ _ hp
  rw [e]
  exact pair_negative_numeral c m h

theorem signed_solution (c : TableContext Γ) (b m : ℕ) (p k h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k) :
    let C := thetaParameter m h
    let col := fun f => integerColumn b f c.q c.F c.R c.S c.N C
    let A := integerTheta b C c.N
    SecondOrderTheta c (-((m : Carrier c) * tableScalar c (signedResidue p k h))) 0
      (col readX) (col readY) (col readV) (signedTable p k c.F c.R c.S c.N A) (b : Carrier c) := by
  intro C col A
  have eq : Γ ⊢[PRAAx] signedTable p k c.F c.R c.S c.N A ≐ col readT := by
    unfold col
    rw [hq]
    exact signed_integer_column b _ _ _ _ _ _ _ hp
  rw [← signed_parameter c m p k h hp hq]
  exact integer_second_order_of_column c b C _ eq

def signedNatural (r : PTm n) := LogarithmExponentialCoefficients.code (ZT.ofNat r)
omit [Coefficients] [ModularCoefficients] in
@[simp] theorem subst_signedNatural {m : ℕ} (σ : Fin n → PTm m) (r : PTm n) :
    Syn.subst σ (signedNatural r) = signedNatural (Syn.subst σ r) := by
  change Syn.subst σ (pairT r zero) = pairT (Syn.subst σ r) zero
  simp only [subst_pairT,PTm.subst_zero]

theorem signed_natural_scalar (c : TableContext Γ) (p k r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k) :
    tableScalar c (signedResidue p k (signedNatural r)) = tableScalar c r := by
  apply constant_table_congr
  rw [hq]
  exact (signed_pair_image _ _ _ _ _ _ hp).eqTrans (pair_image_nat _ _ _ _ _)

#print axioms signed_natural_scalar
#print axioms signed_pair_image
#print axioms signed_integer_column
#print axioms signed_parameter
#print axioms signed_solution

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing

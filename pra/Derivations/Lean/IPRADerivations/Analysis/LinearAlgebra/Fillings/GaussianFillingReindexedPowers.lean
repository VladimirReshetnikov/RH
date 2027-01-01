import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianReindexedPowerColumns
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerPowers

/-! # Evaluating Kronecker monomials at arbitrary powers of a common base

For an address e the output exponent is the sum of the first N
multiplicity digits of e weighted by the coordinate exponents. This
formula also reads padded columns beyond the radix horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.GaussianKroneckerPowers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (decode subst_decode decode_at)
open TerminalFillingKronecker (weightedCounts subst_weightedCounts)
open TerminalNullFrame.MonomialValue (monomial digit_at)
open GaussianFillingAction (monomialColumn subst_monomialColumn monomial_column_at)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPowerColumn (reindexedPowerColumn subst_reindexedPowerColumn reindexedPowerColumn_at)
open GaussianRationalPowerAlgebra (power_composition)
open GaussianRationalReciprocal (power powerF subst_power)
open SpreadMatrixTrace (same row)
open private weighted_counts_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {x w z N i : PTm n}

def powerEntries (f : PTm 2) (x w z N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entry (Syn.shift w) (var 0) ≐ power (Syn.shift z) (inst2 f (var 0) (Syn.shift x)))

ipra_subst powerEntries [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_power,subst_inst2]

theorem powerEntries_at (h : Γ ⊢[PRAAx] powerEntries f x w z N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry w i ≐ power z (inst2 f i x) := by
  ipra_elim h at i with [hi] using [powerEntries,subst_entry,subst_power,subst_inst2]

def degreeData (b N x : PTm n) := pairT b (pairT N x)

ipra_subst degreeData [subst_pairT]

def reindexedDegrees (f : PTm 2) : PTm 2 :=
  let N := fstT (sndT (var 1))
  weightedCounts f (decode (fstT (var 1)) (var 0) N) (sndT (sndT (var 1))) N

theorem reindexedDegrees_at (f : PTm 2) (e b N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (reindexedDegrees f) e (degreeData b N x) ≐
      weightedCounts f (decode b e N) x N := by
  ipra_eval [reindexedDegrees,degreeData,subst_weightedCounts,subst_decode]

theorem monomial_reindexed (b e : PTm n) (h : Γ ⊢[PRAAx] powerEntries f x w z N) :
    Γ ⊢[PRAAx] monomial w b N e ≐ power z (inst2 (reindexedDegrees f) e (degreeData b N x)) := by
  refine Prf.eqTrans ?_ (congrAp2 powerF (reindexedDegrees_at f e b N x).eqSymm (.eqRefl z))
  apply product_of_powers
  ipra_enter [hi] with [h] using [subst_powerEntries,subst_decode]
  exact ipra_chain [digit_at _ _ _ _,congrAp2 powerF (.eqRefl _) (powerEntries_at h hi),
    power_composition _ _ _,congrAp2 powerF (ipra_chain [mul_comm _ _,
      congrMul (decode_at _ _ _ _ hi).eqSymm (.eqRefl _),← weighted_counts_body_at f _ _ _]) (.eqRefl _)]

theorem monomial_reindexed_column (b K : PTm n) (h : Γ ⊢[PRAAx] powerEntries f x w z N) :
    Γ ⊢[PRAAx] same (monomialColumn w b N K)
      (reindexedPowerColumn (reindexedDegrees f) (degreeData b N x) z K) K one := by
  unfold same row
  ipra_enter [he,hj] with [h] using [subst_powerEntries,subst_cell,subst_monomialColumn,
    subst_reindexedPowerColumn,subst_degreeData]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact ipra_chain [monomial_column_at _ _ _ _ _ he,monomial_reindexed _ _ h,
    ← reindexedPowerColumn_at _ _ _ he]

#print axioms subst_powerEntries
#print axioms powerEntries_at
#print axioms subst_degreeData
#print axioms reindexedDegrees_at
#print axioms monomial_reindexed
#print axioms monomial_reindexed_column

end LeanProofs.IPRA.Analysis.GaussianKroneckerPowers

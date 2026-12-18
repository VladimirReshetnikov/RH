import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianHadamardScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues

/-! # Finite products with a common scalar and exponent

Each factor Dᵢ is (Aᵢ q)ᵏ Bᵢ. Moving the product of the Aᵢ to
the overall scalar leaves the common q inside the individual terms.
Neither q nor the Bᵢ need to be nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalScaledProducts

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalHadamardScalar (rational_power_product)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (divide multiply_divide_cancel rationalEq_of_eq rationalEq_refl
  rationalEq_recode multiply_rationalEq_congr)
open RationalGaussianEmbedding (scalarOne)
open RationalNaturalProducts (multiply_shuffle)
open RationalNormalForm (normalize_well_formed)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (product subst_product product_zero product_succ)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ powerF)
open private scalar_one_power times_one_left from IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramColumnHadamard

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B D : PTm 2} {q k N x : PTm n}

def factors (A B D : PTm 2) (q k N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (inst2 D (var 0) (Syn.shift x))
      (multiply (power (multiply (inst2 A (var 0) (Syn.shift x)) (Syn.shift q)) (Syn.shift k))
        (inst2 B (var 0) (Syn.shift x))))

ipra_subst factors [Syn.subst_shift,Syn.shift_subst,subst_rationalEq,subst_inst2,subst_multiply,subst_power]

theorem factors_at {i : PTm n} (h : Γ ⊢[PRAAx] factors A B D q k N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 D i x) (multiply (power (multiply (inst2 A i x) q) k) (inst2 B i x)) := by
  ipra_elim h at i with [hi] using [factors,subst_rationalEq,subst_multiply,subst_power,subst_inst2]

private theorem step (A B : PTm 2) (q k i x : PTm n) :
    let t := multiply (product A i x) (power q i)
    let a := multiply (inst2 A i x) q
    Γ ⊢[PRAAx] multiply (multiply (power t k) (product B i x))
      (multiply (power a k) (inst2 B i x)) ≐
      multiply (power (multiply (product A (succ i) x) (power q (succ i))) k)
        (product B (succ i) x) := by
  intro t a
  have base : Γ ⊢[PRAAx] multiply t a ≐ multiply (product A (succ i) x) (power q (succ i)) :=
    (multiply_shuffle _ _ _ _).eqTrans
      (multiply_congr (product_succ A i x).eqSymm (power_succ q i).eqSymm)
  exact (multiply_shuffle _ _ _ _).eqTrans (multiply_congr
    ((rational_power_product t a k).eqSymm.eqTrans (congrAp2 powerF (.eqRefl k) base))
    (product_succ B i x).eqSymm)

theorem product_factors (h : Γ ⊢[PRAAx] factors A B D q k N x) :
    Γ ⊢[PRAAx] product D N x ≐
      multiply (power (multiply (product A N x) (power q N)) k) (product B N x) := by
  ipra_induct_upto N using [subst_multiply,subst_power,subst_product]
  · have unit : Γ ⊢[PRAAx] multiply (scalarOne : PTm n) scalarOne ≐ scalarOne :=
      times_one_left _ (normalize_well_formed _ _ (le_refl one))
    have e := (multiply_congr (product_zero A x) (power_zero q)).eqTrans unit
    have u := (congrAp2 powerF (.eqRefl k) e).eqTrans (scalar_one_power k)
    exact (product_zero D x).eqTrans ((multiply_congr u (product_zero B x)).eqTrans unit).eqSymm
  ipra_step [ih,hi] with [h] using [subst_factors,subst_multiply,subst_power,subst_product]
  exact (product_succ D _ _).eqTrans ((multiply_rationalEq_congr (rationalEq_of_eq ih)
    (factors_at h hi)).eqTrans (step A B _ _ _ _))

theorem normalized_product (c : PTm n) (h : Γ ⊢[PRAAx] factors A B D q k N x)
    (nz : Γ ⊢[PRAAx] nonzero (product A N x)) :
    Γ ⊢[PRAAx] multiply (power (multiply c (power q N)) k) (product B N x) ≐
      multiply (power (divide c (product A N x)) k) (product D N x) := by
  let a := product A N x
  let b := multiply a (power q N)
  let s := divide c a
  have cancel : Γ ⊢[PRAAx] multiply s b ≐ multiply c (power q N) :=
    (multiply_associative s a _).eqSymm.eqTrans (multiply_rationalEq_congr
      (RationalDivision.rationalEq_trans (rationalEq_of_eq (multiply_divide_cancel c a nz))
        (rationalEq_recode c)) (rationalEq_refl _))
  have split := (congrAp2 powerF (.eqRefl k) cancel.eqSymm).eqTrans (rational_power_product s b k)
  exact (multiply_congr split (.eqRefl _)).eqTrans ((multiply_associative _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (product_factors h).eqSymm))

#print axioms factors_at
#print axioms product_factors
#print axioms normalized_product

end LeanProofs.IPRA.Analysis.RationalScaledProducts

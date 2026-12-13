import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedArithmetic

/-! An exact rational Hankel moment has denominator dividing the
product of the denominators in the unit column. The divisibility
survives normalization at each factor and again at the final sum. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalIntegerNormalization (normalize positive_form)
open RationalArgmin (denominator_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd')

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalIntegerNormalization (normalize_denominator reduced_denominator_identity)
open RationalFiniteSum (term denominator denominator_succ denominator_zero)
open RationalMatrixProductDeterminant (product_cell)
open GaussianRationalRowSpan (columnData)
open RationalRowSpanGaussianEmbedding (columnBody column_body_at)
open TerminalTraceRecovery (hankel trace)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans')

private theorem reduced_dvd (u : ZT n) (D : PTm n) (h : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] dvd (denominatorOf (normalize u D)) D :=
  dvd_of_eq' (positive_form (denominator_positive _))
    ((reduced_denominator_identity u D h).eqTrans ((mul_comm _ _).eqTrans
      (congrMul (normalize_denominator u D h).eqSymm (.eqRefl _))))

private theorem factor_dvd (T Z m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] dvd (denominatorOf (term columnBody j (columnData Z (entry (hankel T m) i) zero)))
      (denominatorOf (term coefficient j Z)) := by
  have e : Γ ⊢[PRAAx] cell (hankel T m) i j ≐ trace T (i+j) := by
    refine (GaussianRationalFiberVandermonde.table_lookup TerminalTraceRecovery.hankelBody m m T i j hi hj).eqTrans ?_
    ipra_eval [TerminalTraceRecovery.hankelBody]
  have f := (column_body_at Z (entry (hankel T m) i) zero j).eqTrans
    (RationalAlgebra.multiply_congr e (.eqRefl _))
  have c : Γ ⊢[PRAAx] term coefficient j Z ≐ cell Z j zero := by
    unfold term
    ipra_eval [coefficient]
  have d : Γ ⊢[PRAAx] denominatorOf (trace T (i+j)) ≐ one := congrSucc (snd_pair _ _)
  exact dvd_congr_left (congrSucc (congrSnd f.eqSymm))
    (dvd_congr ((congrMul d (congrSucc (congrSnd c.eqSymm))).eqTrans (one_mul _))
      (reduced_dvd _ _ (RationalArithmetic.product_denominator_positive _ _)))

private theorem multiply_dvd (a b x y : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (e : Γ ⊢[PRAAx] dvd a x) (f : Γ ⊢[PRAAx] dvd b y) :
    Γ ⊢[PRAAx] dvd (a*b) (x*y) := by
  refine dvd_of_eq' (positive_form (Common.one_le_mul _ _ ha hb)) (w := quo x a * quo y b) ?_
  exact (congrMul (eq_of_dvd' (positive_form ha) e) (eq_of_dvd' (positive_form hb) f)).eqTrans (by ipra_ring)

private theorem prefix_dvd (T Z m i k : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hk : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] dvd (denominator columnBody k (columnData Z (entry (hankel T m) i) zero))
      (denominator coefficient k Z) := by
  ipra_induct_upto k
  · ipra_rw [denominator_zero columnBody,denominator_zero coefficient]
    exact rem_one _
  · ipra_step [ih,hj] with [hi,hk]
    ipra_rw [denominator_succ columnBody,denominator_succ coefficient]
    exact multiply_dvd _ _ _ _ (RationalFiniteSum.denominator_positive _ _ _) (denominator_positive _) ih
      (factor_dvd _ _ _ _ _ hi (le_trans hj hk))

theorem spacing_dvd (T Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] dvd (denominatorOf (exactMoment T Z m i)) (spacing Z m) := by
  let x := columnData Z (entry (hankel T m) i) zero
  have u := product_cell (hankel T m) Z m i zero hi (le_trans (Common.one_le_succ _) hi)
  have h := RationalFiniteSum.denominator_positive (Γ := Γ) columnBody m x
  exact dvd_congr_left (congrSucc (congrSnd u.eqSymm))
    (dvd_trans' (positive_form (denominator_positive _)) (positive_form h)
      (reduced_dvd _ _ h) (prefix_dvd _ _ _ _ _ hi (le_refl _)))

#print axioms spacing_dvd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

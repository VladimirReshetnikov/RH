import IPRADerivations.Algebra.FiniteSeries.CorrectedSeries

/-! # Recover the top degree of a weighted matrix product from one univariate test -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrix_factor_top (f g : PTm 2) (p k F R S X d L C H W Y M x y e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p k) F x)
    (factors : Γ ⊢[PRAAx] factorMatches (evalFormBody matrixRowBody) (matrixTaylorBody f) g
      p k F R S X d L H
      (tripleData (pw p k) F R S d L Y (formData (pw p k) F R S d L M))
      (tripleData (pw p k) F R S d L M x) y)
    (w : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p k
    let N := wordLength d L
    let i := wordIndex d L e d
    let V := tripleData q F R S d L Y (formData q F R S d L M)
    let A := weightedSum (matrixTaylorBody f) q F N H W (tripleData q F R S d L M x)
    let U := totalPrefactor g q F R S d L C H W y
    Γ ⊢[PRAAx] entry (jetMul q F R S N (wordTable d L q F U)
        (jetExponential p k F R S X d N A (quo d two))) i ≐
      entry (residualProduct (evalFormBody matrixRowBody) q F R S p d L C H W V) i := by
  intro q N i V A U
  have rows := matrix_taylor_orders f q F R S d L M x H low
  have sum := word_orders_prefix _ _ _ _ _ _ _ _ W _ rows (le_refl H)
  have split := cleared_residual_factor (evalFormBody matrixRowBody) (matrixTaylorBody f) g
    p k F R S X d L C H W V (tripleData q F R S d L M x) y hp hq hF hR rows factors
  exact (cleared_product_top p k F R S X d L U A (quo d two) e hp hF sum.andE₁ sum.andE₂ w).eqTrans
    (entry_congr split.eqSymm (.eqRefl i))

/-- The quotient table depends on the rows and the input series, but is shared
by all multiplicities, all residual factors and all words of degree d. -/
theorem corrected_matrix_top [CoordinateCoefficients] (f : PTm 2) (p k F R S X d L C H W Y M x e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le d k)
    (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p k) F x)
    (div : Γ ⊢[PRAAx] indexDivisible p F (succ d) (correctedSeries f p k F R S X d Y x))
    (w : Γ ⊢[PRAAx] word d L e d) :
    let q := pw p k
    let N := wordLength d L
    let i := wordIndex d L e d
    let V := tripleData q F R S d L Y (formData q F R S d L M)
    let A := weightedSum (matrixTaylorBody f) q F N H W (tripleData q F R S d L M x)
    let y := tripleData q F R S d L M (pairT p (correctedSeries f p k F R S X d Y x))
    let U := totalPrefactor matrixQuotientBody q F R S d L C H W y
    Γ ⊢[PRAAx] entry (jetMul q F R S N (wordTable d L q F U)
        (jetExponential p k F R S X d N A (quo d two))) i ≐
      entry (residualProduct (evalFormBody matrixRowBody) q F R S p d L C H W V) i := by
  intro q N i V A y U
  exact matrix_factor_top f matrixQuotientBody p k F R S X d L C H W Y M x y e hp hq hF hR low
    (correction_factors f p k F R S X d L Y x M H hp hk hq hF hR low div) w

#print axioms matrix_factor_top
#print axioms corrected_matrix_top

end LeanProofs.IPRA.Algebra.FiniteSeries

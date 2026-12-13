import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeTerms

/-! An individual word of the scalar exponential product gives the
monomial on the slot variables times the divided direction polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalPowerAlgebra (power_product)
open MonomialValue (monomial digitBody digit_at paired_product)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalJetDivisibility (multiFact)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exponential_digit_split (M m N x y b e i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    let A := degreeCounts b e N
    let v := pairedPowerData M m x y b e
    Γ ⊢[PRAAx] inst2 (exponentialDigit pairingBody) i v ≐
      qmul (inst2 digitFactor i A) (inst2 pairedPower i v) := by
  intro A v
  rw [digit_factor_at]
  refine (exponential_digit_at _ _ _ _ _).eqTrans ?_
  refine qmul_congr ?_ (paired_power_at _ _ _ _ _ _ _).eqSymm
  ipra_rw [(degree_counts_at b e N i hi).eqSymm] using
    [GaussianRationalPolynomialExponential.subst_inverseFactorial]

theorem exponential_word_pairing (M m N x y b e : PTm n) :
    let A := degreeCounts b e N
    Γ ⊢[PRAAx] exponentialWord pairingBody (bilinearData M m x y) b N e ≐
      qmul (reciprocalWeight (multiFact A N))
        (qmul (monomial y b N e) (monomial (linearApply M x m N) b N e)) := by
  intro A
  refine Prf.eqTrans ?_ (qmul_congr (factorial_product A N)
    (paired_power_product M m N x y b e))
  refine paired_product _ _ _ _ _ _ _ ?_
  unfold A
  ipra_enter [hi] using [subst_pairedPowerData,subst_degreeCounts,subst_bilinearData,subst_pairT]
  exact exponential_digit_split _ _ _ _ _ _ _ _ hi

theorem exponential_word_value (M m N U y b e z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    let A := degreeCounts b e N
    let x := powerVector b z U
    Γ ⊢[PRAAx] exponentialWord pairingBody (bilinearData M m x y) b N e ≐
      qmul (monomial y b N e)
        (GaussianRationalHorner.evaluate (dividedPrefix M m b (pw b U) A N) z) :=
  (exponential_word_pairing _ _ _ _ _ _ _).eqTrans
    ((GaussianRationalPowerAlgebra.commute_nested _ _ _).eqTrans
      (qmul_congr (.eqRefl _) (divided_row_value _ _ _ _ _ _ _ hb h).eqSymm))

#print axioms exponential_digit_split
#print axioms exponential_word_pairing
#print axioms exponential_word_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

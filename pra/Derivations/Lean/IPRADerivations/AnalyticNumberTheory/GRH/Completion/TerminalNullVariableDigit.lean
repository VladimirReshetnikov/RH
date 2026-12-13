import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionEstimate

/-! Evaluate an encoded monomial at an arbitrary vector of Gaussian rationals. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (substitutedExponent totalDegree
  digit_of_exponent_sum labelRange subst_labelRange labelPowerSum subst_labelPowerSum)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero canonical)
open GaussianRationalReciprocal (power subst_power power_zero power_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right qone_canonical)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative power_add)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_canonical)
open GaussianRationalProductAlgebra (product_multiply)
open GaussianRationalFiniteSum (sum subst_sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (row column rowBody columnBody row_entry column_entry
  rowSumBody columnSumBody row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open TerminalFillingKronecker (labelCounts subst_labelCounts label_counts_total_degree
  label_power_sum_as_substitution label_power_sum_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def variablePower (w b e i : PTm n) := power (entry w i) (dg b i e)
ipra_subst variablePower [dg,pw,subst_ap2]

def digitBody : PTm 2 :=
  variablePower (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def monomial (w b N e : PTm n) := qprod digitBody N (pairT w (pairT b e))
ipra_subst monomial

theorem digit_at (w b e i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT w (pairT b e)) ≐ variablePower w b e i := by
  ipra_eval [digitBody,subst_variablePower]

theorem monomial_canonical (w b N e : PTm n) :
    Γ ⊢[PRAAx] canonical (monomial w b N e) := product_canonical _ _ _

theorem monomial_congr {w b N e f : PTm n} (h : Γ ⊢[PRAAx] e ≐ f) :
    Γ ⊢[PRAAx] monomial w b N e ≐ monomial w b N f := by
  ipra_rw [h] using [subst_monomial]

theorem paired_product (A B C : PTm 2) (N x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 A (var 0) (Syn.shift x) ≐
        qmul (inst2 B (var 0) (Syn.shift y)) (inst2 C (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] qprod A N x ≐ qmul (qprod B N y) (qprod C N z) := by
  ipra_induct_upto N using [subst_qprod,subst_qmul]
  · ipra_rw [product_zero,product_zero,product_zero] using [subst_qmul]
    exact (qmul_one_right _ qone_canonical).eqSymm
  · ipra_step [ih,hi] using [subst_qprod,subst_qmul]
    refine (product_succ _ _ _).eqTrans ((qmul_congr ih (h.allOpen.wk.wk.impE hi)).eqTrans ?_)
    exact (qmul_shuffle _ _ _ _).eqTrans (qmul_congr (product_succ _ _ _).eqSymm
      (product_succ _ _ _).eqSymm)

#print axioms digit_at
#print axioms monomial_canonical
#print axioms monomial_congr
#print axioms paired_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

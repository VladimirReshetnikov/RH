import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkVector

/-! Evaluate a monomial given by its exponent vector. The vector interpretation
makes multiplication exact at every degree, including above the digit radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power powerF subst_power power_zero)
open GaussianRationalPowerAlgebra (power_add power_composition)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_zero product_succ)
open TerminalFillingKronecker (mergeCounts subst_mergeCounts merged_counts_at)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MonomialValue (monomial digit_at paired_product)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

def countPowerBody : PTm 2 :=
  power (entry (fstT (var 1)) (var 0)) (entry (sndT (var 1)) (var 0))

def countProduct (w A U : PTm n) := qprod countPowerBody U (pairT w A)
ipra_subst countProduct

theorem count_power_at (w A j : PTm n) :
    Γ ⊢[PRAAx] inst2 countPowerBody j (pairT w A) ≐ power (entry w j) (entry A j) := by
  ipra_eval [countPowerBody,subst_power,subst_entry]

theorem count_product_merge (w A B U : PTm n) :
    Γ ⊢[PRAAx] countProduct w (mergeCounts A B U) U ≐
      qmul (countProduct w A U) (countProduct w B U) := by
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_mergeCounts,subst_pairT]
  refine (count_power_at _ _ _).eqTrans (Prf.eqTrans ?_
    (qmul_congr (count_power_at _ _ _) (count_power_at _ _ _)).eqSymm)
  exact (congrAp2 powerF (merged_counts_at _ _ _ _ hi) (.eqRefl _)).eqTrans (power_add _ _ _)

theorem count_product_digits (w b U i : PTm n) :
    Γ ⊢[PRAAx] countProduct w (degreeCounts b i U) U ≐ monomial w b U i := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_degreeCounts,subst_pairT]
  exact (count_power_at _ _ _).eqTrans ((congrAp2 powerF (degree_counts_at _ _ _ _ hj)
    (.eqRefl _)).eqTrans (digit_at _ _ _ _).eqSymm)

theorem count_product_prefix (d U A z j : PTm n) (hj : Γ ⊢[PRAAx] le j U) :
    Γ ⊢[PRAAx] countProduct (markedVector d U z) A j ≐ power z (prefixIndex d U A j) := by
  ipra_induct_upto j using [subst_countProduct,subst_markedVector,subst_power,subst_prefixIndex]
  · refine (product_zero _ _).eqTrans ?_
    exact (power_zero _).eqSymm.eqTrans (congrAp2 powerF (prefix_zero _ _ _).eqSymm (.eqRefl _))
  · ipra_step [ih,hk] with [hj] using
      [subst_countProduct,subst_markedVector,subst_power,subst_prefixIndex]
    ipra_scope k sh Δ
    have h := le_trans hk hj
    refine (product_succ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (congrAp2 powerF (prefix_succ _ _ _ _).eqSymm (.eqRefl _))
    refine Prf.eqTrans ?_ (power_add _ _ _).eqSymm
    refine qmul_congr ih ((count_power_at _ _ _).eqTrans ?_)
    exact (congrAp2 powerF (.eqRefl _) (marked_vector_at _ _ _ _ h)).eqTrans
      (power_composition _ _ _)

theorem count_product_marked (d U A z : PTm n) :
    Γ ⊢[PRAAx] countProduct (markedVector d U z) A U ≐ power z (marked d U A) :=
  count_product_prefix _ _ _ _ _ (le_refl _)

theorem marked_monomial (d U i z : PTm n) (hi : Γ ⊢[PRAAx] lt i (pw (succ d) U))
    (hd : Γ ⊢[PRAAx] MinorSubst.digitTotal (succ d) U i ≐ d) :
    Γ ⊢[PRAAx] monomial (markedVector d U z) (succ d) U i ≐ power z (readIndex d U i) :=
  (count_product_digits _ _ _ _).eqSymm.eqTrans ((count_product_marked _ _ _ _).eqTrans
    (congrAp2 powerF (marked_reconstruction _ _ _ hi hd) (.eqRefl _)))

#print axioms count_power_at
#print axioms count_product_merge
#print axioms count_product_digits
#print axioms count_product_prefix
#print axioms count_product_marked
#print axioms marked_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

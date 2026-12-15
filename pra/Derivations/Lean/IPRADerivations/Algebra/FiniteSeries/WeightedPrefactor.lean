import IPRADerivations.Algebra.FiniteSeries.WeightedFactors
import IPRADerivations.Algebra.FiniteSeries.WeightedWords
import IPRADerivations.Algebra.FiniteSeries.WordProduct

/-! # Group dilated prefactors in a weighted product

Each row contributes a word table and an arbitrary second factor.
The residual word table C occurs once, independently of the weights. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.FamilyComposition

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def residualProduct (h : PTm 2) (q F R S p d L C H W z : PTm n) :=
  let N := wordLength d L
  jetMul q F R S N (wordDilation q F d L p (wordTable d L q F C))
    (weightedProduct h q F R S N H W z)
omit [Coefficients] in
ipra_subst residualProduct [subst_jetMul,subst_wordLength,subst_wordDilation,subst_wordTable,subst_weightedProduct]

def totalPrefactor (g : PTm 2) (q F R S d L C H W y : PTm n) :=
  wordProduct d L q F R S C (weightedWords g d L q F R S H W y)
omit [Coefficients] in
ipra_subst totalPrefactor [subst_wordProduct,subst_weightedWords]

theorem weighted_prefactor (h g f : PTm 2) (q F R S p d L H W z y x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eq : Γ ⊢[PRAAx] A ≐ weightedProduct f q F R S (wordLength d L) H W x)
    (split : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift H) ⟶
      inst2 h (var 0) (Syn.shift z) ≐
        jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift (wordLength d L))
          (inst2 (mapFamily dilateProgram g) (var 0) (Syn.shift (dilateData d L q F p y)))
          (inst2 f (var 0) (Syn.shift x)))) :
    let N := wordLength d L
    let T := wordTable d L q F (weightedWords g d L q F R S H W y)
    Γ ⊢[PRAAx] weightedProduct h q F R S N H W z ≐ jetMul q F R S N (wordDilation q F d L p T) A := by
  have pref := word_dilation_weighted_words g d L q F R S p H W y hq hF hR
  exact (weighted_product_mul _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR split).eqTrans
    (jet_mul_congr _ _ _ _ _ pref eq).eqSymm

theorem residual_product_factor (h g : PTm 2) (q F R S p d L C H W z y A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eq : Γ ⊢[PRAAx] weightedProduct h q F R S (wordLength d L) H W z ≐
      jetMul q F R S (wordLength d L)
        (wordDilation q F d L p (wordTable d L q F (weightedWords g d L q F R S H W y))) A) :
    let N := wordLength d L
    let T := wordTable d L q F (totalPrefactor g q F R S d L C H W y)
    Γ ⊢[PRAAx] residualProduct h q F R S p d L C H W z ≐
      jetMul q F R S N (wordDilation q F d L p T) A := by
  intro N T
  refine (jet_mul_congr q F R S N (.eqRefl _) eq).eqTrans ?_
  have pref := word_dilation_product d L q F R S p C (weightedWords g d L q F R S H W y)
    (le_trans Common.one_le_two hq) hF
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ pref (.eqRefl _)).eqSymm
  exact (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqSymm

#print axioms weighted_prefactor
#print axioms residual_product_factor

end LeanProofs.IPRA.Algebra.FiniteSeries

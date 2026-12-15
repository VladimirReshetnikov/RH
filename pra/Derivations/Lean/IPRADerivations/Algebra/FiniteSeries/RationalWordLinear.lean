import IPRADerivations.Algebra.FiniteSeries.RationalWordCombination
import IPRADerivations.Algebra.FiniteSeries.RationalRootWordRead
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples

/-! # A single prefactor for a weighted family of word reads

All summands use the same polynomial power and denominator. Only the
prefactors and their scalar weights vary. The identity is exact before
taking residues and requires no primality or integrality assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalConvolutionLinear
open RationalPolynomialPowers (power subst_power)
open RationalPolynomialProductGaussianEmbedding (product)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalNaturalFractions (unitWeight subst_unitWeight)
open RationalFiniteSum (sum)
open RationalSumLinearity (scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2)

def wordProductData (d L A B r : PTm n) :=
  let N := wordLength d L
  RationalConvolutionLinear.productData (wordFamilyData d L A) (power B N r) N (r*N)
ipra_subst wordProductData [subst_wordLength,subst_wordFamilyData,subst_power,RationalConvolutionLinear.subst_productData]

theorem word_product_term (d L W A B r e t j : PTm n) :
    let i := wordIndex d L e t
    let x := wordProductData d L A B r
    Γ ⊢[PRAAx] inst2 (weightedBody (products (wordFamily f))) j (pairT W (pairT x i)) ≐
      multiply (entry W j) (wordPowerRead d L (rationalWordTable d L (inst2 f j A)) B r e t) := by
  intro i x
  refine (weighted_at _ _ _ _ _).eqTrans (multiply_congr (.eqRefl _) (entry_congr ?_ (.eqRefl _)))
  exact (products_at _ _ _ _ _ _).eqTrans (product_left_congr _ _ _ (word_family_at _ _ _ _ _))

theorem weighted_word_read (d L W A T B r e t : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d) :
    let P := weightedTable f W A T (wordBlock d L)
    Γ ⊢[PRAAx] wordPowerRead d L (rationalWordTable d L P) B r e t ≐
      weightedCoefficient (products (wordFamily f)) W (wordProductData d L A B r) T (wordIndex d L e t) := by
  dsimp only
  have low := word_index_lt d L e t w ht
  refine product_weighted (wordFamily f) W (wordFamilyData d L A) T
    (rationalWordTable d L (weightedTable f W A T (wordBlock d L)))
    (power B (wordLength d L) r) (wordLength d L) (r*wordLength d L) (wordIndex d L e t)
    (le_trans (le_of_lt low) (le_add_right _ _)) ?_
  ipra_enter [hi] with [low] using [subst_wordIndex,subst_wordLength,subst_rationalWordTable,
    subst_weightedTable,subst_wordBlock,subst_wordFamilyData,subst_weightedCoefficient]
  exact weighted_word_table _ _ _ _ _ _ _ (lt_of_le_of_lt hi low)

def wordPowerTerms (g : PTm 2) (d L W A T B r e t c y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift T) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ multiply (entry (Syn.shift W) (var 0))
        (unitWeight (wordPowerRead (Syn.shift d) (Syn.shift L)
          (rationalWordTable (Syn.shift d) (Syn.shift L) (inst2 f (var 0) (Syn.shift A)))
          (Syn.shift B) (Syn.shift r) (Syn.shift e) (Syn.shift t)) (Syn.shift c)))
ipra_subst wordPowerTerms [subst_inst2,subst_entry,subst_multiply,subst_unitWeight,subst_wordPowerRead,
  subst_rationalWordTable,Syn.subst_shift,Syn.shift_subst]

theorem weighted_word_sum (g : PTm 2) (d L W A T B r e t c y : PTm n)
    (w : Γ ⊢[PRAAx] word d L e t) (ht : Γ ⊢[PRAAx] le t d)
    (terms : Γ ⊢[PRAAx] wordPowerTerms f g d L W A T B r e t c y) :
    let P := weightedTable f W A T (wordBlock d L)
    Γ ⊢[PRAAx] sum g T y ≐ unitWeight (wordPowerRead d L (rationalWordTable d L P) B r e t) c := by
  intro P
  unfold unitWeight
  refine Prf.eqTrans ?_ (multiply_congr (weighted_word_read f d L W A T B r e t w ht).eqSymm (.eqRefl _))
  refine Prf.eqTrans ?_ (multiply_commutative _ _)
  refine Prf.eqTrans ?_ (sum_homogeneous _ _ _ _)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hj] using [subst_pairT,subst_wordProductData,subst_wordIndex,
    RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]
  refine (terms.allOpen.wk.impE hj).eqTrans (Prf.eqTrans ?_ (scaled_term _ _ _ _).eqSymm)
  refine (multiply_associative _ _ _).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans ?_)
  exact multiply_congr (.eqRefl _) (word_product_term _ _ _ _ _ _ _ _ _ _).eqSymm

#print axioms word_product_term
#print axioms weighted_word_read
#print axioms weighted_word_sum

end LeanProofs.IPRA.Algebra.FiniteSeries

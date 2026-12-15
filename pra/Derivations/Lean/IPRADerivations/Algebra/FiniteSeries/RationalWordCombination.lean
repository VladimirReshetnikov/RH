import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedPolynomial
import IPRADerivations.Algebra.FiniteSeries.RationalWordTable
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! # Packing commutes with weighted combinations of rational tables

Every family member uses the same support mask and the same low
address. At a rejected address each summand is exactly zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalConvolutionLinear

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2)

def wordFamilyData (d L A : PTm n) := pairT (pairT d L) A
ipra_subst wordFamilyData

def wordFamily : PTm 2 :=
  let x := fstT (var 1)
  rationalWordTable (fstT x) (sndT x) (inst2 f (var 0) (sndT (var 1)))

theorem word_family_at (d L A j : PTm n) :
    Γ ⊢[PRAAx] inst2 (wordFamily f) j (wordFamilyData d L A) ≐
      rationalWordTable d L (inst2 f j A) := by
  ipra_eval [wordFamily,wordFamilyData,subst_rationalWordTable,subst_inst2]
  have u := congrInst2 f (.eqRefl j) (snd_pair (Γ := Γ) (pairT d L) A)
  change Γ ⊢[PRAAx] rationalWordTable d L (inst2 f j (sndT (pairT (pairT d L) A))) ≐ _
  ipra_rw [u] using [subst_rationalWordTable]

theorem word_family_entry (d L A i j : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (inst2 (wordFamily f) j (wordFamilyData d L A)) i ≐
      RationalArithmetic.select (eqb (inst2 wordMask i (pairT d L)) zero) scalarZero
        (entry (inst2 f j A) (rem i (wordBlock d L))) :=
  (entry_congr (word_family_at f d L A j) (.eqRefl i)).eqTrans (rational_word_at _ _ _ _ hi)

theorem weighted_word_table (d L W A T i : PTm n) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (rationalWordTable d L (weightedTable f W A T (wordBlock d L))) i ≐
      weightedCoefficient (wordFamily f) W (wordFamilyData d L A) T i := by
  refine (rational_word_at _ _ _ _ hi).eqTrans ?_
  ipra_cases (Common.eqb_zero_or_one (inst2 wordMask i (pairT d L)) zero) as [off,on] with [hi]
  · refine (select_zero _ _ _ off).eqTrans (Prf.eqSymm ?_)
    refine RationalSumZero.sum_of_zero _ _ _ ?_
    ipra_enter [_hj] with [hi,off] using [subst_wordLength,subst_wordFamilyData,subst_pairT,
      subst_inst2,subst_eqb,subst_scalarZero]
    refine (weighted_at _ _ _ _ _).eqTrans ?_
    exact (multiply_congr (.eqRefl _) ((word_family_entry f _ _ _ _ _ hi).eqTrans
      (select_zero _ _ _ off))).eqTrans (RationalDivision.multiply_zero_right _)
  refine (select_one _ _ _ on).eqTrans ((table_at f _ _ _ _ _
    (div_mod_at (word_block_pos d L)).andE₂).eqTrans ?_)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] with [hi,on] using [subst_wordLength,subst_wordFamilyData,subst_pairT,
    subst_inst2,subst_eqb,rem,subst_wordBlock]
  refine (weighted_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (weighted_at _ _ _ _ _).eqSymm)
  exact multiply_congr (.eqRefl _) ((word_family_entry f _ _ _ _ _ hi).eqTrans
    (select_one _ _ _ on)).eqSymm

#print axioms word_family_at
#print axioms word_family_entry
#print axioms weighted_word_table

end LeanProofs.IPRA.Algebra.FiniteSeries

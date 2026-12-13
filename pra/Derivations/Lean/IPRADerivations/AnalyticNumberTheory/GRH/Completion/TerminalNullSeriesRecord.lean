import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesProduct

/-! Pack a selected product into the replay format. Padded and zero
cells have an empty list, so they require no network realization. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def packPower (J i G Z t a : PTm n) :=
  pairT (pairT J i) (pairT (pairT G Z) (pairT t a))
ipra_subst packPower

theorem pack_length (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerLength (packPower J i G Z t a) ≐ i :=
  (congrSnd (fst_pair _ _)).eqTrans (snd_pair _ _)

theorem pack_scalar (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerScalar (packPower J i G Z t a) ≐ a :=
  (congrSnd ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (snd_pair _ _)


theorem pack_indices (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerIndices (packPower J i G Z t a) ≐ J :=
  (congrFst (fst_pair _ _)).eqTrans (fst_pair _ _)

theorem pack_grades (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerGrades (packPower J i G Z t a) ≐ G :=
  (congrFst ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (fst_pair _ _)

theorem pack_values (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerValues (packPower J i G Z t a) ≐ Z :=
  (congrSnd ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))).eqTrans (snd_pair _ _)

theorem pack_extra (J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerExtra (packPower J i G Z t a) ≐ t :=
  (congrFst ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _))).eqTrans (fst_pair _ _)

theorem pack_term (p W D J i G Z t a : PTm n) :
    Γ ⊢[PRAAx] powerTerm p W D (packPower J i G Z t a) ≐
      multiply a (powerFraction p W D J G Z i t) := by
  unfold powerTerm
  ipra_rw [pack_scalar,pack_indices,pack_grades,pack_values,pack_length,pack_extra] using [subst_multiply,subst_powerFraction]

def seriesPack (p W D I J G Z C U i b : PTm n) :=
  packPower J i (endList p J zero G i) (endList p J one Z i)
    (seriesExtra W D I G i (totalDegree C i)) (multiply b (seriesUnits U i))
ipra_subst seriesPack [totalDegree]

theorem series_pack_at (p W D I J G Z C U i b j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    let v := seriesPack p W D I J G Z C U i b
    Γ ⊢[PRAAx] picked p (powerIndices v) (powerGrades v) j ≐ entry G j ⋏
      picked p (powerIndices v) (powerValues v) j ≐ entry Z j := by
  intro v
  unfold v seriesPack
  ipra_rw [pack_indices,pack_grades,pack_values] using [subst_picked]
  exact .andI (end_list_picked _ _ _ _ _ _ hj) (end_list_picked _ _ _ _ _ _ hj)

def emptyPack : PTm n := packPower zero zero zero zero zero scalarZero
ipra_subst emptyPack

theorem empty_pack_term (p W D : PTm n) :
    Γ ⊢[PRAAx] powerTerm p W D emptyPack ≐ scalarZero :=
  (pack_term _ _ _ _ _ _ _ _ _).eqTrans (multiply_zero_left _)

#print axioms pack_length
#print axioms pack_scalar
#print axioms pack_indices
#print axioms pack_grades
#print axioms pack_values
#print axioms pack_extra
#print axioms pack_term
#print axioms series_pack_at
#print axioms empty_pack_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

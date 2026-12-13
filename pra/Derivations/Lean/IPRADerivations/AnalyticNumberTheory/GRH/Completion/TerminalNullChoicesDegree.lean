import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesTables
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCutoffSupport

/-! The cumulative degree dominates the selected lower orders. In
particular the repeated count and the digit budget hold separately
on each nonzero summand of the power expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem walk_charge (p E J R v i j : PTm n)
    (h : Γ ⊢[PRAAx] walkCharges p E J R v i) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] jumpCharge p E J R v j := by
  ipra_elim h at j with [hj] using [walkCharges,subst_jumpCharge]

theorem walk_total (p E J R v i : PTm n)
    (h : Γ ⊢[PRAAx] walkCharges p E J R v i) :
    Γ ⊢[PRAAx] le (couplingTotal p E J i) (digit R v i) := by
  ipra_induct_upto i using [subst_couplingTotal,subst_digit]
  · unfold couplingTotal
    exact le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)
  · ipra_step [ih,hj] with [h] using [subst_couplingTotal,subst_digit,subst_walkCharges]
    refine le_congr (coupling_total_succ _ _ _ _).eqSymm (.eqRefl _)
      (le_trans (add_le_add₂ ih (le_refl _)) ?_)
    exact walk_charge _ _ _ _ _ _ _ h hj

theorem xi_pick_total (p N A E J B m R v i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero)) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    Γ ⊢[PRAAx] le (couplingTotal p (chosenTable N L M E u i) (chosenTable N L M J u i) i)
      (digit R v i) := by
  intro M L
  apply walk_total
  unfold M L walkCharges
  ipra_enter [hj] with [hp,ha,hu,h] using [subst_couplingInputs,subst_jumpCharge,subst_xiChoices,
    subst_chosenTable,subst_xiPick,subst_scalarZero,subst_repeatedCount,Fermat.subst_prime]
  exact xi_pick_charge _ _ _ _ _ _ _ _ _ _ _ _ hp ha hu h hj

theorem xi_outer_total (p N A E J B m R i k t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (ht : Γ ⊢[PRAAx] lt t (pw R i * pw (xiChoices p N J m) i)) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiOuterTerm p N A J B m R i k t ≐ scalarZero)) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    let u := picksWord M i t
    Γ ⊢[PRAAx] le (couplingTotal p (chosenTable N L M E u i) (chosenTable N L M J u i) i) k := by
  intro M L u
  have w := decode_words _ _ _ _ _ ht hk
  exact le_congr (.eqRefl _) w.andE₁ (xi_pick_total _ _ _ _ _ _ _ _ _ _ _ hp ha w.andE₂
    (xi_outer_live _ _ _ _ _ _ _ _ _ _ h).andE₂.andE₂)

theorem xi_outer_support (p N A E J B m R i k t d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (ht : Γ ⊢[PRAAx] lt t (pw R i * pw (xiChoices p N J m) i)) (hk : Γ ⊢[PRAAx] lt k R)
    (h : Γ ⊢[PRAAx] neg (xiOuterTerm p N A J B m R i k t ≐ scalarZero)) (hd : Γ ⊢[PRAAx] le k d) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    let u := picksWord M i t
    let F := chosenTable N L M E u i
    let G := chosenTable N L M J u i
    Γ ⊢[PRAAx] le i (quo d two) ⋏ le (repeatedCount p G i) (quo d two) ⋏ indicesFit p d F G i := by
  intro M L u F G
  have z := le_trans (xi_outer_total _ _ _ _ _ _ _ _ _ _ _ hp ha ht hk h) hd
  have half := coupling_half p d F G i hp z
  exact .andI (le_trans (repeated_count_le p G i hp) half) (.andI half
    (coupling_bounds p d F G i hp z).andE₂.andE₂)

#print axioms walk_charge
#print axioms walk_total
#print axioms xi_pick_total
#print axioms xi_outer_total
#print axioms xi_outer_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

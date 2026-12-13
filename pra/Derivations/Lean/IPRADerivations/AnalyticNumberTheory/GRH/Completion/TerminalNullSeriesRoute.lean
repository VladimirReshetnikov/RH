import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesCell

/-! Routed cells with zero contribution disappear from the replay.
Any remaining slot reads the specified grade and coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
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

def cellResult (p V D z v : PTm n) :=
  integral p (powerScalar v) ⋏ z ≐ powerTerm p V D v
ipra_subst cellResult

theorem routed_pack_term (p V D I W N A J B m R k r i t Y v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hw : Γ ⊢[PRAAx] coefficients p W (succ N)) (hk : Γ ⊢[PRAAx] lt k R)
    (hv : Γ ⊢[PRAAx] v ≐ routedPack p V D I W N A J B m R k r i t Y)
    (hf : Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero) ⟶
      cellFactors p V D I N A J B m R k i t Y) :
    Γ ⊢[PRAAx] cellResult p V D (xiCell p D I W N A J B m R k r i t) v := by
  ipra_cases (eq_or_ne (xiCell p D I W N A J B m R k r i t) scalarZero) as [z,nz]
    with [hp,hV,hD,ha,hw,hk,hv,hf]
  · have e := hv.eqTrans (select_one _ _ _ (eqb_of_eq z))
    ipra_rw [e] using [subst_cellResult]
    exact .andI (integral_congr p (pack_scalar _ _ _ _ _ _) (TerminalJetExponential.zero_integral _ hp))
      (z.eqTrans (empty_pack_term _ _ _).eqSymm)
  have e := hv.eqTrans (select_zero _ _ _ (eqb_of_ne nz))
  ipra_rw [e] using [subst_cellResult]
  exact live_pack_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hV hD ha hw hk nz (hf.impE nz)

def slotReads (p v Y j : PTm n) :=
  picked p (powerIndices v) (powerGrades v) j ≐ entry (fstT (fstT Y)) j ⋏
  picked p (powerIndices v) (powerValues v) j ≐ entry (sndT (fstT Y)) j
ipra_subst slotReads

theorem routed_pack_slot (p V D I W N A J B m R k r i t Y v j : PTm n)
    (hv : Γ ⊢[PRAAx] v ≐ routedPack p V D I W N A J B m R k r i t Y)
    (hj : Γ ⊢[PRAAx] lt j (powerLength v)) :
    Γ ⊢[PRAAx] neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero) ⋏
      lt j i ⋏ slotReads p v Y j := by
  ipra_cases (eq_or_ne (xiCell p D I W N A J B m R k r i t) scalarZero) as [z,nz] with [hv,hj]
  · have e := hv.eqTrans (select_one _ _ _ (eqb_of_eq z))
    ipra_rw [e] at hj using [subst_powerLength]
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) (pack_length _ _ _ _ _ _) hj)
  have e := hv.eqTrans (select_zero _ _ _ (eqb_of_ne nz))
  ipra_rw [e] at hj using [subst_powerLength]
  have low := lt_congr (.eqRefl _) (pack_length _ _ _ _ _ _) hj
  refine .andI nz (.andI low ?_)
  ipra_rw [e] using [subst_slotReads]
  unfold slotReads
  exact series_pack_at _ _ _ _ _ _ _ _ _ _ _ _ low

#print axioms routed_pack_term
#print axioms routed_pack_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

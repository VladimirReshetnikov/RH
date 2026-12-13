import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenLive

/-! A nonzero term of the flattened coupling sum is a single
coefficient of the selected coupling times a prime-integral multiplier. -/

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
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_zero prefix_succ power)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside product_lookup product subst_product)
open RationalFiniteSum (subst_sum)
open TerminalJetChain (sum_of_zero)
open RationalPolynomialProductGaussianEmbedding (coefficient_zero coefficient_succ subst_coefficient)
open RationalGaussianRealPart (rational_sum_zero)
open TerminalJetExponential (add_zero_right)
open RationalFiniteSum (sum_well_formed)
open Totatives (sg_lt sg_le)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique divide_spec)
open RationalSumLinearity (scaled_term sum_homogeneous scaledBody)
open GaussianRationalFiniteProduct (offset_at)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients zero_integral padded_integral)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_piece_factor (p N A J B L k i w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p (entry A i) (succ N))
    (hb : Γ ⊢[PRAAx] integral p (entry B i))
    (nz : Γ ⊢[PRAAx] neg (xiPiece p N A J B L k i w ≐ scalarZero)) :
    let K := pw p (entry J i)
    let R := pathRadix N L
    let u := lastJump R w K k
    let c := pathMultiplier (entry A i) N R w K (entry B i)
    Γ ⊢[PRAAx] lt u (succ N) ⋏ integral p c ⋏
      (xiPiece p N A J B L k i w ≐ multiply c (entry (entry A i) u)) := by
  intro K R u c
  have h := live_piece_factor (entry A i) N R w K k (entry B i)
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) nz
  exact .andI h.andE₁ (.andI (integral_multiply _ _ _ hp hb
    (path_prefix_integral _ _ _ _ _ _ hp ha)) h.andE₂)

theorem xi_flat_choice (N L m t : PTm n)
    (ht : Γ ⊢[PRAAx] lt t (m*pathWidth N L)) :
    let W := pathWidth N L
    Γ ⊢[PRAAx] lt (quo t W) m ⋏ lt (rem t W) W := by
  intro W
  have h := path_width_positive (Γ := Γ) N L
  exact .andI (Division.quo_lt_of_lt_mul (Common.pos_of_one_le h)
    (lt_congr (.eqRefl _) (mul_comm _ _) ht)) (rem_lt t W h)

theorem xi_flat_factor (p N A J B L k t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p (entry A (quo t (pathWidth N L))) (succ N))
    (hb : Γ ⊢[PRAAx] integral p (entry B (quo t (pathWidth N L))))
    (nz : Γ ⊢[PRAAx] neg (inst2 xiFlatBody t (xiFlatData p N A J B L k) ≐ scalarZero)) :
    let i := quo t (pathWidth N L)
    let w := rem t (pathWidth N L)
    let K := pw p (entry J i)
    let R := pathRadix N L
    let u := lastJump R w K k
    let c := pathMultiplier (entry A i) N R w K (entry B i)
    Γ ⊢[PRAAx] lt u (succ N) ⋏ integral p c ⋏
      (inst2 xiFlatBody t (xiFlatData p N A J B L k) ≐ multiply c (entry (entry A i) u)) := by
  intro i w K R u c
  have e := xi_flat_body_at (Γ := Γ) p N A J B L k t
  have h := xi_piece_factor p N A J B L k i w hp ha hb (.impI (nz.wk.impE (e.wk.eqTrans Prf.hyp0)))
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (e.eqTrans h.andE₂.andE₂))

#print axioms xi_piece_factor
#print axioms xi_flat_choice
#print axioms xi_flat_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

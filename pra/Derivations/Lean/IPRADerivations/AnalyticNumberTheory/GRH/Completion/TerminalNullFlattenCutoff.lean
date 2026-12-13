import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenFactor

/-! Each nonzero flattened summand satisfies the joint digit cutoff
at the degree being read. No cancellation in the full sum is needed. -/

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

open TerminalJetExponential (starts subst_starts starts_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem xi_piece_order (p N A J B L k i w e : PTm n)
    (ha : Γ ⊢[PRAAx] starts (entry A i) (succ N) (pw p e + one))
    (nz : Γ ⊢[PRAAx] neg (xiPiece p N A J B L k i w ≐ scalarZero)) :
    Γ ⊢[PRAAx] le (couplingDegree p e (entry J i)) k := by
  have h := live_piece (entry A i) N (pathRadix N L) w (pw p (entry J i)) k (entry B i) nz
  exact le_congr (mul_comm _ _) (.eqRefl _) (path_order _ _ _ _ _ _ _ ha h.andE₂)

theorem xi_flat_cutoff (p N A J B E L m k t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (ht : Γ ⊢[PRAAx] lt t (m*pathWidth N L))
    (nz : Γ ⊢[PRAAx] neg (inst2 xiFlatBody t (xiFlatData p N A J B L k) ≐ scalarZero)) :
    let i := quo t (pathWidth N L)
    Γ ⊢[PRAAx] le (couplingDegree p (entry E i) (entry J i)) k ⋏
      lt (entry E i + entry J i) (slotDigits p k) := by
  intro i
  have hi := (xi_flat_choice N L m t ht).andE₁
  have h : Γ ⊢[PRAAx] starts (entry A i) (succ N) (pw p (entry E i) + one) := by
    unfold i
    ipra_elim ha at (quo t (pathWidth N L)) with [hi] using [couplingInputs,subst_starts,subst_entry]
  have e := xi_flat_body_at (Γ := Γ) p N A J B L k t
  have low := xi_piece_order p N A J B L k i (rem t (pathWidth N L)) (entry E i) h
    (.impI (nz.wk.impE (e.wk.eqTrans Prf.hyp0)))
  exact .andI low (coupling_degree_lt _ _ _ _ hp low)

#print axioms xi_piece_order
#print axioms xi_flat_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

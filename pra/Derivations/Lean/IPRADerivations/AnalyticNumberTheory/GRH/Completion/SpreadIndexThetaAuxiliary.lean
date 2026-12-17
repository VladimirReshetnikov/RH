import IPRADerivations.Analysis.Polynomials.Products.RationalSplitColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaAuxiliary

/-! # The auxiliary packet has no support cost

A one-row response is repeated by the sequence decoder. The
accompanying support is one in its first slot and zero elsewhere.
Only the response matrix and the group column need input bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaAuxiliary

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open Primes (prime)
open RationalArithmetic (select_one select_zero)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarOne)
open RationalIntegralBuffers (integer)
open RationalIntegralColumns (weightedTail weightedRow weighted_at subst_weightedTail)
open RationalWeightedDot (column subst_column)
open RationalWeightedLocal (weighted ordinary subst_coefficients)
open TerminalThetaPolynomial (response support group packetBounds subst_response subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a g P C d N G X t : PTm n}

theorem bit_bound (x : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] weighted p scalarOne (bit x) := by
  ipra_cases (eq_or_ne x zero) as [e,ne] with [hp]
  · exact RationalWeightedLocal.congr _ (.eqRefl _) (select_one _ _ _ (eqb_of_eq e))
      (ordinary _ _ hp (integer _ _ hp))
  · exact RationalWeightedLocal.congr _ (.eqRefl _) (select_zero _ _ _ (eqb_of_ne ne))
      (RationalWeightedLocal.empty _ _ hp)

theorem support_bound (P C d G X : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] column p scalarOne (support (packet P C d G X)) X d zero := by
  unfold column
  ipra_enter [hx] with [hp] using [subst_prime,subst_scalarOne,subst_support,subst_packet,
    subst_coefficients,subst_cell]
  ipra_rw [support_at _ _ _ _ _ _ hx] using [subst_coefficients]
  exact RationalWeightedLocal.constant _ hp (bit_bound _ hp)

theorem response_bound (C X : PTm n) (ht : Γ ⊢[PRAAx] lt t G)
    (src : Γ ⊢[PRAAx] weightedTail p a P G zero N d) :
    Γ ⊢[PRAAx] weightedTail p a (response (packet P C d G X) t) X zero N d := by
  unfold weightedTail weightedRow
  ipra_enter [_hx,hi,low] with [ht,src] using [subst_weightedTail,subst_response,subst_packet,
    subst_coefficients,subst_cell]
  ipra_rw [response_at _ _ _ _ _ _ _ _ ht] using [subst_coefficients]
  exact weighted_at src ht hi low

theorem packet_bound (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (src : Γ ⊢[PRAAx] weightedTail p a P G zero N d)
    (proj : Γ ⊢[PRAAx] column p g C G (d+d) zero) :
    Γ ⊢[PRAAx] packetBounds p a scalarOne g (packet P C d G X) d N G X := by
  refine .andI (support_bound _ _ _ _ _ hp) (.andI ?_ ?_)
  · ipra_rw [group_at _ _ _ _ _] using [subst_column]
    exact proj
  · ipra_enter [ht] with [src] using [subst_weightedTail,subst_response,subst_packet]
    exact response_bound _ _ ht src

#print axioms support_bound
#print axioms response_bound
#print axioms packet_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaAuxiliary

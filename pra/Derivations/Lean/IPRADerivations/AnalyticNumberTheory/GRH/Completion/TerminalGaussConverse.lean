import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussPrices

/-! Recover the full weighted test from the homogeneous prices, including at degree zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (select_one select_zero multiply negative)
open RationalGaussianEmbedding (scalarOne)
open TerminalLatticeSample.Pairing (monic monic_entry subst_monic)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open TerminalIndexedValuation (pays scaled subst_pays)
open Fermat (subst_prime)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (multiply_guard)
open RationalAlgebra (negative_congr multiply_negative negative_involution)
open RationalGaussianEmbedding (embed embed_congr embed_recode embed_one embed_canonical embed_multiply)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalLocalCoefficient (transfer integer)
open TerminalWeightedLocal (negate weighted)
open TerminalIndexedHomogeneous (prices subst_prices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem first_paid (p a b F m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] pays p (entry (monic F m) zero) a b zero := by
  have h := (unit p F m hp).andE₂
  unfold pays
  ipra_enter [hn] with [h]
  ipra_zle sl (zero_le zero) with ZT.toZ_eq h

theorem rest_paid (p a b C m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] prices p a b C m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] pays p (entry (normalized C m) (succ i)) a b (succ i) := by
  have hs := slot_range _ _ hi
  have e := (distance m _ hs).eqTrans (congrSucc (slot_complement _ _ hi))
  ipra_specialize h at (slot m i) as u with [hs] using [prices,subst_pays]
  ipra_rw [e] at u using [subst_pays]
  unfold normalized
  ipra_rw [tail _ _ _ hi,ascending_at _ _ _ hi] using [subst_pays]
  exact (TerminalIndexedValuation.scaled _ _ _ _ _ hp).iffMpr
    (TerminalWeightedLocal.left _ _ _ _ hp (integer _ _ hp)
      (negate _ _ _ hp ((TerminalIndexedValuation.scaled _ _ _ _ _ hp).iffMp u)))

theorem to_paid (p a b C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] prices p a b C m) :
    Γ ⊢[PRAAx] allPaid p a b (normalized C m) m := by
  unfold allPaid
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_prices,subst_normalized]
  ipra_scope i sh Δ shifting [p,a,b,C,m]
  ipra_cases (zero_or_succ i) as [hz,hs] with [hi,hp,h]
  · ipra_rw [hz] using [subst_pays]
    exact first_paid _ _ _ _ _ hp
  · ipra_rw [hs] using [subst_pays]
    exact rest_paid _ _ _ _ _ _ hp h (le_congr hs (.eqRefl _) hi)

#print axioms first_paid
#print axioms rest_paid
#print axioms to_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

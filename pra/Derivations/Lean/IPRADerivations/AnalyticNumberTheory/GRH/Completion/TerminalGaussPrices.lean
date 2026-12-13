import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSlope

/-! Recover the homogeneous prices from a weighted test on the descending monic polynomial. -/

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
open TerminalIndexedValuation (pays subst_pays)
open Fermat (subst_prime)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (one_mul_canonical)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (multiply_guard)
open RationalAlgebra (negative_congr multiply_negative negative_involution)
open RationalGaussianEmbedding (embed embed_congr embed_recode embed_one embed_canonical embed_multiply)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open TerminalLocalCoefficient (transfer integer)
open TerminalWeightedLocal (negate)
open TerminalIndexedHomogeneous (prices subst_prices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem undo (p c x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] TerminalWeightedLocal.weighted p c (multiply scalarOne (negative x))) :
    Γ ⊢[PRAAx] TerminalWeightedLocal.weighted p c x := by
  have e : Γ ⊢[PRAAx] embed (negative (multiply scalarOne (negative x))) ≐ embed x :=
    (embed_congr (negative_congr (multiply_negative _ _))).eqTrans
      ((embed_congr (negative_involution _)).eqTrans
        ((embed_recode _).eqTrans ((embed_multiply _ _).eqTrans
          ((qmul_congr embed_one (.eqRefl _)).eqTrans (one_mul_canonical _ (embed_canonical _))))))
  refine transfer _ ?_ (negate _ _ _ hp h)
  exact canonical_equal_of_embedding _ _ (multiply_guard _ _) (multiply_guard _ _)
    ((embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) e.eqSymm).eqTrans
      (embed_multiply _ _).eqSymm))

theorem of_paid (p a b C m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] allPaid p a b (normalized C m) m) :
    Γ ⊢[PRAAx] prices p a b C m := by
  unfold prices
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_allPaid,subst_normalized]
  ipra_scope i sh Δ shifting [p,a,b,C,m]
  ipra_rw [distance _ _ hi] using [subst_pays]
  apply (TerminalIndexedValuation.scaled _ _ _ _ _ hp).iffMpr
  apply undo _ _ _ hp
  apply (TerminalIndexedValuation.scaled _ _ _ _ _ hp).iffMp
  ipra_rw [(read_slot C' _ _ hi).eqSymm] using [subst_pays]
  exact entry_paid _ _ _ _ _ _ h (slot_range _ _ hi)

#print axioms undo
#print axioms of_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

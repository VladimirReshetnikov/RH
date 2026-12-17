import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedColumns
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarSplit

/-! # Complementary weights for a split polynomial

Multiply one tail by a constant c and the other by a polynomial
scaled by 1/c. The weight 1/c may be distributed between the
second tail and the original coefficients of that polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open Primes (prime)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply recode subst_multiply subst_recode)
open RationalConstantMatrix (buffer buffer_before buffer_last subst_buffer)
open RationalDivision (reciprocal reciprocal_guard multiply_reciprocal_right multiply_reciprocal_left
  multiply_one_right multiply_recode_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalIntegralBuffers (transfer integer)
open RationalNormalForm (normalize_fixed_point)
open RationalPolynomialBuffersGaussianEmbedding (pad_lookup pad_coefficient_before pad_coefficient_after
  pad_tail_range)
open RationalPrimeValuation (nonzero)
open RationalScalarRows (scaledBuffer subst_scaledBuffer scaledPrefix scaled_prefix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q c g G m d i : PTm n}

namespace RationalWeightedLocal

theorem constant (d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] weighted p q c) :
    Γ ⊢[PRAAx] coefficients p q (buffer c d) (succ d) := by
  unfold coefficients
  ipra_enter [hi] with [hp,hc] using [Fermat.subst_prime,subst_weighted,subst_buffer]
  ipra_scope i sh Δ shifting [d]
  ipra_cases (lt_or_le i d') as [early,last] with [hp,hc,hi]
  · exact congr _ (.eqRefl _) (buffer_before _ _ _ early) (empty _ _ hp)
  · have e := le_antisymm (Common.le_of_lt_succ hi) last
    exact congr _ (.eqRefl _) ((entry_congr (.eqRefl _) e).eqTrans (buffer_last _ _)) hc

private theorem scaled_at (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] multiply q c ≐ recode g)
    (hg : Γ ⊢[PRAAx] coefficients p g G m) (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] weighted p q (entry (scaledBuffer G m c d) i) := by
  let t := monus (succ d) m
  let C := scaledPrefix G m c
  have len : Γ ⊢[PRAAx] length C ≐ m := sequence_length _ _ _
  have room : Γ ⊢[PRAAx] lt i (t+length C) :=
    lt_congr (.eqRefl _) ((add_comm m t).eqTrans (congrAdd (.eqRefl _) len.eqSymm))
      (lt_of_lt_of_le hi (Common.le_add_monus _ _))
  have read := pad_lookup C t i room
  ipra_cases (lt_or_le i t) as [early,late] with [hp,eq,hg,read,room,len]
  · exact congr _ (.eqRefl _) (read.eqTrans (pad_coefficient_before _ _ _ early)) (empty _ _ hp)
  · have hj := lt_congr (.eqRefl _) len (pad_tail_range _ _ _ late room)
    have e := (read.eqTrans (pad_coefficient_after _ _ _ late)).eqTrans (scaled_prefix_at G m c _ hj)
    refine congr _ (.eqRefl _) e (transfer _ ?_ (get _ _ _ _ _ hg hj))
    exact (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr eq (.eqRefl _)).eqTrans (multiply_recode_left _ _))

theorem scaled_buffer (d : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] multiply q c ≐ recode g)
    (hg : Γ ⊢[PRAAx] coefficients p g G m) :
    Γ ⊢[PRAAx] coefficients p q (scaledBuffer G m c d) (succ d) := by
  unfold coefficients
  ipra_enter [hi] with [hp,eq,hg] using [Fermat.subst_prime,subst_multiply,subst_recode,
    subst_coefficients,subst_scaledBuffer]
  exact scaled_at hp eq hg hi

end RationalWeightedLocal

namespace RationalIntegralColumns

variable {A B b h k l : PTm n}

theorem auxiliary_buffer (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (ha : Γ ⊢[PRAAx] weightedTail p c A h k l d) :
    Γ ⊢[PRAAx] auxiliary p A (buffer c d) h k l d :=
  auxiliary_of_weights hp (multiply_reciprocal_right _ hc) ha
    (RationalWeightedLocal.constant _ hp (transfer _ (multiply_reciprocal_left _ hc) (integer _ _ hp)))

theorem auxiliary_split (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (inv : Γ ⊢[PRAAx] multiply b g ≐ reciprocal c)
    (hb : Γ ⊢[PRAAx] weightedTail p b B h k l d)
    (hg : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p g G m) :
    Γ ⊢[PRAAx] auxiliary p B (scaledBuffer G m (reciprocal c) d) h k l d := by
  have cancel := (multiply_associative b g c).eqSymm.eqTrans
    ((multiply_congr inv (.eqRefl _)).eqTrans (multiply_reciprocal_left _ hc))
  have scale := (multiply_associative g c (reciprocal c)).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_reciprocal_right _ hc)).eqTrans (multiply_one_right _))
  exact auxiliary_of_weights hp cancel hb (RationalWeightedLocal.scaled_buffer d hp scale hg)

theorem auxiliary_reciprocal (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (hb : Γ ⊢[PRAAx] weightedTail p (reciprocal c) B h k l d)
    (hg : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p G m) :
    Γ ⊢[PRAAx] auxiliary p B (scaledBuffer G m (reciprocal c) d) h k l d := by
  refine auxiliary_split hp hc ((multiply_one_right _).eqTrans
    (normalize_fixed_point _ (reciprocal_guard _))) hb ?_
  unfold RationalWeightedLocal.coefficients
  ipra_enter [hi] with [hp,hg] using [Fermat.subst_prime,subst_scalarOne,
    RationalIntegralBuffers.subst_coefficients]
  exact RationalWeightedLocal.ordinary _ _ hp (RationalIntegralBuffers.get _ _ _ _ hg hi)

#print axioms auxiliary_buffer
#print axioms auxiliary_split
#print axioms auxiliary_reciprocal

end RationalIntegralColumns

end LeanProofs.IPRA.Analysis

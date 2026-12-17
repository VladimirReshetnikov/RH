import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedReduction

/-! Integrality through the monic Horner remainder. The incoming
polynomial may have any degree and only its own coefficient list
is tested. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.RationalIntegralReduction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add)
open RationalPolynomialBuffersGaussianEmbedding (zeros_lookup pad_lookup pad_coefficient_after)
open RationalPolynomialMonicCompanionGaussianEmbedding (normalized_length)
open RationalPolynomialConstantInjectionGaussianEmbedding (inject subst_inject constantRow
  constant_last constant_other coefficient_lookup)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (stage subst_stage stage_zero
  zeroRows zero_rows_lookup remainder_coefficient_well_formed)
open RationalDivision (multiply_one_left)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalNormalForm (normalize_fixed_point)
open RationalIntegralCompanion (rows subst_rows get)
open RationalIntegralBuffers (transfer integer scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term (p C m r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length C ≐ one)
    (h : Γ ⊢[PRAAx] integral p (entry C zero)) :
    Γ ⊢[PRAAx] integral p (entry (constantRow C m zero zero r) zero) := by
  ipra_by_cases e : succ r ≐ m with *
  · have lengthOne := (zero_add _).eqTrans ((normalized_length C).eqTrans len)
    have read := (entry_congr (constant_last C m zero zero r e) (.eqRefl zero)).eqTrans
      ((pad_lookup _ _ _ (le_congr (.eqRefl _) lengthOne.eqSymm (le_refl one))).eqTrans
      ((pad_coefficient_after _ _ _ (le_refl _)).eqTrans (entry_congr (.eqRefl _) (monus_self _))))
    exact transfer _ read (scale _ _ _ _ hp (integer _ _ hp) h
      (le_congr (.eqRefl _) len.eqSymm (le_refl _)))
  · have small : neg (succ r ≐ m) :: Γ ⊢[PRAAx] lt zero (succ (zero+zero)) :=
      (succ_monus_succ _ _).eqTrans (zero_le _)
    exact transfer _ ((entry_congr (constant_other C m zero zero r e) (.eqRefl zero)).eqTrans
      (zeros_lookup _ _ small)) (integer _ _ hp)

theorem insert (p C m R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length C ≐ one)
    (h : Γ ⊢[PRAAx] integral p (entry C zero)) (v : Γ ⊢[PRAAx] rows p R m) :
    Γ ⊢[PRAAx] rows p (inject R C m zero zero) m := by
  unfold rows
  ipra_enter [hr] with [hp,len,h,v] using [Fermat.subst_prime,subst_integral,subst_length,subst_entry,subst_rows]
  exact transfer _ (coefficient_lookup _ _ _ _ _ _ _ hr (zero_le _))
    (integral_add _ _ _ hp (get _ _ _ _ v hr) (term _ _ _ _ hp len h))

theorem empty (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rows p (zeroRows m zero) m := by
  unfold rows
  ipra_enter [hr] with [hp] using [Fermat.subst_prime]
  exact transfer _ ((entry_congr (zero_rows_lookup _ _ _ hr) (.eqRefl zero)).eqTrans
    (zeros_lookup one zero (le_refl one))) (integer _ _ hp)

def progress (p F H m L j : PTm n) :=
  le j L ⟶ rows p (stage F H m zero zero j) m

ipra_subst progress [subst_rows,subst_stage]

theorem unit_weight (p H L : PTm n) (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] rows p H L) :
    Γ ⊢[PRAAx] RationalWeightedCompanion.rows p scalarOne H L := by
  unfold RationalWeightedCompanion.rows
  ipra_enter [hi] with [hp,h] using [Fermat.subst_prime,subst_rows,subst_scalarOne]
  exact RationalWeightedLocal.ordinary _ _ hp (get _ _ _ _ h hi)

/-- Removing weight one is valid on the computed stage, whose entries
are normalized even when the input codes were not. -/
theorem of_unit_weight (p F H m L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] RationalWeightedCompanion.rows p scalarOne (stage F H m zero zero L) m) :
    Γ ⊢[PRAAx] rows p (stage F H m zero zero L) m := by
  ipra_cases zero_or_succ L as [z,s] with [hp,h]
  · ipra_rw [z,stage_zero] using [subst_stage,subst_rows]
    exact empty _ _ hp
  ipra_rw [s] at h using [subst_stage,RationalWeightedCompanion.subst_rows]
  ipra_rw [s] using [subst_stage,subst_rows]
  unfold rows
  ipra_enter [hi] with [h] using [subst_stage,RationalWeightedCompanion.subst_rows,subst_scalarOne]
  ipra_scope i sh Δ shifting [F,H,L]
  have canonical := remainder_coefficient_well_formed F' H' _ zero zero (pred L') i zero hi (zero_le _)
  exact transfer _ ((multiply_one_left _).eqTrans (normalize_fixed_point _ canonical)).eqSymm
    (RationalWeightedCompanion.get _ _ _ _ _ h hi)

theorem output (p F H m L : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hF : Γ ⊢[PRAAx] rowShape F m zero)
    (hH : Γ ⊢[PRAAx] rowShape H L zero) (f : Γ ⊢[PRAAx] rows p F m) (h : Γ ⊢[PRAAx] rows p H L) :
    Γ ⊢[PRAAx] rows p (stage F H m zero zero L) m :=
  of_unit_weight p F H m L hp (RationalWeightedReduction.output _ _ _ _ _ _ hp hm hF hH f
    (unit_weight _ _ _ hp h))

#print axioms output

end LeanProofs.IPRA.Analysis.RationalIntegralReduction

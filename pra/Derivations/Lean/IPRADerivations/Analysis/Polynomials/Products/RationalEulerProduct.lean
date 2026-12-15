import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionShift
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel

/-! # Euler derivative of a finite rational convolution

If the Euler derivative of P agrees with u Q through the requested
degree, the product A P has derivative (Euler A) P + u A Q there. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalEulerProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contribution contribution_inside contribution_outside)
open RationalArithmetic (add)
open RationalAlgebra (add_congr multiply_associative)
open RationalNaturalProducts (multiply_interchange multiply_split_nat)
open RationalPolynomialProductGaussianEmbedding (coefficient contribution_body_at contributionBody)
open GaussianRationalPolynomialProduct (data subst_data)
open GaussianRationalSyntheticBounds (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def markWord (A N : PTm n) := sequence
  (multiply (natCode (var 0)) (entry (var 1) (var 0))) (succ N) A
ipra_subst markWord

theorem mark_word_at (A N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] entry (markWord A N) i ≐ multiply (natCode i) (entry A i) := by
  refine (sequence_decode _ hi).eqTrans ?_
  simp only [inst2,subst_multiply,subst_natCode,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

def eulerPrefix (P Q L N u : PTm n) := Fm.all
  (le (var 0) (Syn.shift N) ⟶ le (var 0) (Syn.shift L) ⟶
    multiply (natCode (var 0)) (entry (Syn.shift P) (var 0)) ≐
      multiply (natCode (Syn.shift u)) (entry (Syn.shift Q) (var 0)))
ipra_subst eulerPrefix [Syn.subst_shift,Syn.shift_subst]

theorem euler_read (P Q L N u k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u)
    (hk : Γ ⊢[PRAAx] le k N) (hl : Γ ⊢[PRAAx] le k L) :
    Γ ⊢[PRAAx] multiply (natCode k) (entry P k) ≐ multiply (natCode u) (entry Q k) := by
  ipra_elim h at k with [hk,hl] using [eulerPrefix,subst_natCode,subst_multiply,subst_entry]

theorem euler_jump (P Q L N u i k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] multiply (natCode (monus k i)) (jumpValue P L i k) ≐
      multiply (natCode u) (jumpValue Q L i k) := by
  ipra_cases (lt_or_le k i) as [late,early] with [h,hk]
  · exact (multiply_congr (.eqRefl _) (jump_back _ _ _ _ late)).eqTrans ((multiply_zero_right _).eqTrans
      ((multiply_congr (.eqRefl _) (jump_back _ _ _ _ late)).eqTrans (multiply_zero_right _)).eqSymm)
  refine (multiply_congr (.eqRefl _) (jump_live _ _ _ _ early)).eqTrans (Prf.eqTrans ?_
    (multiply_congr (.eqRefl _) (jump_live _ _ _ _ early)).eqSymm)
  ipra_cases (lt_or_le L (monus k i)) as [out,ok] with [h,hk]
  · exact (multiply_congr (.eqRefl _) (padded_outside _ _ _ out)).eqTrans ((multiply_zero_right _).eqTrans
      ((multiply_congr (.eqRefl _) (padded_outside _ _ _ out)).eqTrans (multiply_zero_right _)).eqSymm)
  exact (multiply_congr (.eqRefl _) (padded_inside _ _ _ (Common.lt_succ_of_le ok))).eqTrans
    ((euler_read _ _ _ _ _ _ h (le_trans (Common.monus_le_self _ _) hk) ok).eqTrans
      (multiply_congr (.eqRefl _) (padded_inside _ _ _ (Common.lt_succ_of_le ok))).eqSymm)

theorem euler_cell (A P Q L N u i k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u) (hk : Γ ⊢[PRAAx] le k N)
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] multiply (natCode k) (contribution A P L k i) ≐
      add (contribution (markWord A N) P L k i) (multiply (natCode u) (contribution A Q L k i)) := by
  refine (multiply_congr (.eqRefl _) (contribution_jump _ _ _ _ _)).eqTrans (Prf.eqTrans ?_
    (add_congr ((contribution_jump _ _ _ _ _).eqTrans
      (multiply_congr (mark_word_at A N i hi) (.eqRefl _))) (multiply_congr (.eqRefl _)
      (contribution_jump _ _ _ _ _))).eqSymm)
  have d : Γ ⊢[PRAAx] multiply (natCode k) (multiply (entry A i) (jumpValue P L i k)) ≐
      multiply (natCode (i + monus k i)) (multiply (entry A i) (jumpValue P L i k)) := by
    ipra_cases (lt_or_le k i) as [late,early]
    · have zero := (multiply_congr (.eqRefl (entry A i)) (jump_back P L _ _ late)).eqTrans (multiply_zero_right _)
      exact (multiply_congr (.eqRefl _) zero).eqTrans ((multiply_zero_right _).eqTrans
        ((multiply_congr (.eqRefl _) zero).eqTrans (multiply_zero_right _)).eqSymm)
    exact multiply_congr (by ipra_congr (natCode (var 0) : PTm 1) with [eq_add_of_le early]) (.eqRefl _)
  refine d.eqTrans ((multiply_split_nat _ _ _).eqTrans (add_congr (multiply_associative _ _ _).eqSymm ?_))
  exact (multiply_interchange _ _ _).eqTrans ((multiply_congr (.eqRefl _)
    (euler_jump _ _ _ _ _ _ _ h hk)).eqTrans (multiply_interchange _ _ _))

theorem euler_coefficient (A P Q L N u k : PTm n)
    (h : Γ ⊢[PRAAx] eulerPrefix P Q L N u) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] multiply (natCode k) (coefficient A P L (succ N) k) ≐
      add (coefficient (markWord A N) P L (succ N) k)
        (multiply (natCode u) (coefficient A Q L (succ N) k)) := by
  refine (RationalSumLinearity.sum_homogeneous contributionBody (succ N) (natCode k)
    (data A P L k)).eqSymm.eqTrans ?_
  refine Prf.eqTrans ?_ (add_congr (.eqRefl _) (RationalSumLinearity.sum_homogeneous
    contributionBody (succ N) (natCode u) (data A Q L k)))
  refine Prf.eqTrans ?_ (RationalSumAdditivity.sum_additive _ _ _ _ _)
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] with [h,hk] using [subst_pairT,subst_natCode,subst_data,subst_markWord,subst_eulerPrefix]
  refine (RationalSumLinearity.scaled_term _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (contribution_body_at _ _ _ _ _)).eqTrans ?_)
  refine (euler_cell _ _ _ _ _ _ _ _ h hk hi).eqTrans (Prf.eqTrans ?_
    (RationalSumAdditivity.added_term _ _ _ _ _).eqSymm)
  exact add_congr (contribution_body_at _ _ _ _ _).eqSymm ((RationalSumLinearity.scaled_term _ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (contribution_body_at _ _ _ _ _))).eqSymm

#print axioms mark_word_at
#print axioms euler_read
#print axioms euler_jump
#print axioms euler_cell
#print axioms euler_coefficient

end LeanProofs.IPRA.Analysis.RationalEulerProduct

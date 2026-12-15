import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionSwap
import IPRADerivations.Analysis.Polynomials.Products.RationalEulerProduct
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPowers
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Euler derivative of an arbitrary positive or zero polynomial power -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.RationalEulerProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (add_congr multiply_congr multiply_commutative multiply_associative)
open RationalDivision (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at
  contribution_inside contribution_outside product product_lookup subst_product contributionBody)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open GaussianRationalPolynomialProduct (data subst_data)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalNaturalProducts (multiply_split_nat)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def markedPower (A N K i : PTm n) :=
  product (powerPrefix A N K (pred i)) (markWord A N) (pred i*N) N
ipra_subst markedPower

theorem previous_mark (A N K i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] multiply (natCode i) (coefficient A (markedPower A N K i) (i*N) (succ N) k) ≐
      multiply (natCode i) (coefficient (markWord A N) (powerPrefix A N K i) (i*N) (succ N) k) := by
  ipra_cases (zero_or_succ i) as [z,pos] with [hi,hk]
  · ipra_rw [z] using [subst_natCode,subst_coefficient,subst_markedPower,subst_powerPrefix,subst_multiply]
    exact (multiply_zero_left _).eqTrans (multiply_zero_left _).eqSymm
  have h : _ ⊢[PRAAx] lt (pred i) K := le_trans (le_congr pos (.eqRefl _) (le_refl i)) (le_of_lt hi)
  unfold markedPower
  ipra_rw [pos,pred_succ,prefix_succ _ _ _ _ h,succ_mul] using
    [subst_product,subst_powerPrefix,subst_coefficient,subst_natCode,subst_multiply]
  exact multiply_congr (.eqRefl _) (swap_increments _ _ _ _ _ _ hk)

#print axioms previous_mark

theorem mark_recur (A N K i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i K) (hk : Γ ⊢[PRAAx] le k N)
    (ih : Γ ⊢[PRAAx] eulerPrefix (powerPrefix A N K i) (markedPower A N K i) (i*N) N i) :
    Γ ⊢[PRAAx] multiply (natCode k) (entry (powerPrefix A N K (succ i)) k) ≐
      multiply (natCode (succ i)) (entry (markedPower A N K (succ i)) k) := by
  let P := powerPrefix A N K i
  let E := markWord A N
  have t := le_trans hk (le_add_left N (i*N))
  have lhs := (entry_congr (prefix_succ A N K i hi) (.eqRefl k)).eqTrans
    ((product_lookup _ _ _ _ _ t).eqTrans (coefficient_low_flip _ _ _ _ _ hk))
  have rhs : Γ ⊢[PRAAx] entry (markedPower A N K (succ i)) k ≐ coefficient E P (i*N) (succ N) k := by
    unfold markedPower
    ipra_rw [pred_succ] using [subst_entry,subst_product,subst_powerPrefix]
    exact (product_lookup _ _ _ _ _ t).eqTrans (coefficient_low_flip _ _ _ _ _ hk)
  refine (multiply_congr (.eqRefl _) lhs).eqTrans ((euler_coefficient _ _ _ _ _ _ _ ih hk).eqTrans ?_)
  refine (add_congr (.eqRefl _) (previous_mark A N K i k hi hk)).eqTrans ?_
  refine Prf.eqTrans ?_ (multiply_congr (.eqRefl _) rhs.eqSymm)
  ipra_rw [succ_eq_add_one i] using [subst_multiply,subst_natCode]
  refine (RationalAlgebra.add_commutative _ _).eqTrans (Prf.eqTrans ?_ (multiply_split_nat _ _ _).eqSymm)
  exact add_congr (.eqRefl _) ((multiply_commutative _ _).eqTrans
    (RationalSumConstants.multiply_one_right _ (RationalPolynomialProductGaussianEmbedding.coefficient_well_formed _ _ _ _ _))).eqSymm

#print axioms mark_recur

def eulerBounded (P Q L N u : PTm n) := Fm.all
  (lt (var 0) (Syn.shift (succ N)) ⟶ le (var 0) (Syn.shift L) ⟶
    multiply (natCode (var 0)) (entry (Syn.shift P) (var 0)) ≐
      multiply (natCode (Syn.shift u)) (entry (Syn.shift Q) (var 0)))
ipra_subst eulerBounded [Syn.subst_shift,Syn.shift_subst]

theorem euler_bound_read (P Q L N u : PTm n) (h : Γ ⊢[PRAAx] eulerBounded P Q L N u) :
    Γ ⊢[PRAAx] eulerPrefix P Q L N u := by
  unfold eulerPrefix
  ipra_enter [hk,hl] with [h] using [subst_eulerBounded,subst_entry,subst_natCode,subst_multiply]
  have hi := Common.lt_succ_of_le hk
  ipra_elim h at (var 0) with [hi,hl] using [eulerBounded,subst_entry,subst_natCode,subst_multiply]

theorem advance_mark (A N K i : PTm n) (hi : Γ ⊢[PRAAx] lt i K)
    (ih : Γ ⊢[PRAAx] eulerBounded (powerPrefix A N K i) (markedPower A N K i) (i*N) N i) :
    Γ ⊢[PRAAx] eulerBounded (powerPrefix A N K (succ i)) (markedPower A N K (succ i)) (succ i*N) N (succ i) := by
  unfold eulerBounded
  ipra_enter [hk,_hl] with [hi,ih] using [subst_eulerBounded,subst_powerPrefix,subst_markedPower,
    subst_multiply,subst_natCode,subst_entry]
  exact mark_recur _ _ _ _ _ hi (Common.le_of_lt_succ hk) (euler_bound_read _ _ _ _ _ ih)

theorem mark_prefix (A N K j : PTm n) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] eulerPrefix (powerPrefix A N K j) (markedPower A N K j) (j*N) N j := by
  apply euler_bound_read
  ipra_binduct_upto j using [subst_eulerBounded,subst_powerPrefix,subst_markedPower]
  · unfold eulerBounded
    ipra_enter [_hk,hl] using [subst_natCode,subst_entry,subst_multiply]
    have z := le_antisymm (le_congr (.eqRefl _) (zero_mul _) hl) (zero_le _)
    ipra_rw [z] using [subst_natCode,subst_entry,subst_multiply]
    exact (multiply_zero_left _).eqTrans (multiply_zero_left _).eqSymm
  · ipra_step [ih,hi] with [hj] using [subst_eulerBounded,subst_powerPrefix,subst_markedPower]
    exact advance_mark _ _ _ _ (le_trans hi hj) ih

theorem power_euler (A N K k : PTm n) (hk : Γ ⊢[PRAAx] le k N)
    (hl : Γ ⊢[PRAAx] le k (K*N)) :
    Γ ⊢[PRAAx] multiply (natCode k) (entry (RationalPolynomialPowers.power A N K) k) ≐
      multiply (natCode K) (entry (markedPower A N K K) k) :=
  euler_read _ _ _ _ _ _ (mark_prefix _ _ _ _ (le_refl _)) hk hl

#print axioms euler_bound_read
#print axioms advance_mark
#print axioms mark_prefix
#print axioms power_euler

end LeanProofs.IPRA.Analysis.RationalEulerProduct

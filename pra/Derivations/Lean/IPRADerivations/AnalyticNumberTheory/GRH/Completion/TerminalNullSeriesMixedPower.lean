import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedStep

/-! Euler identity on every low coefficient of the rational power
program. All exponents and the coefficient list are internal. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalFiniteSum (subst_sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialProductGaussianEmbedding (coefficient subst_coefficient contribution_body_at contribution_inside contribution_outside)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding (contributionBody)
open GaussianRationalPolynomialProduct (data subst_data)
open RationalArithmetic (select_zero select_one)
open Totatives (sg_lt sg_le)
open GaussianRationalSyntheticBounds (natCode natCode_add subst_natCode)
open RationalArithmetic (add subst_add multiply_guard)
open RationalAlgebra (add_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode subst_sequence)
open RationalPolynomialProductGaussianEmbedding (contribution subst_contribution)
open RationalPolynomialProductGaussianEmbedding (product product_lookup subst_product)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

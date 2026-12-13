import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftLocal
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! Euler weighting on ascending coefficients and the local power law. -/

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

theorem multiply_interchange (x y z : PTm n) :
    Γ ⊢[PRAAx] multiply x (multiply y z) ≐ multiply y (multiply x z) :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem multiply_split_nat (x i j : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (i+j)) x ≐ add (multiply (natCode i) x) (multiply (natCode j) x) :=
  (multiply_commutative _ _).eqTrans ((multiply_congr (.eqRefl _) (natCode_add i j).eqSymm).eqTrans
    ((RationalAlgebra.multiply_add _ _ _).eqTrans (add_congr (multiply_commutative _ _) (multiply_commutative _ _))))

#print axioms mark_word_at
#print axioms euler_read
#print axioms multiply_interchange
#print axioms multiply_split_nat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

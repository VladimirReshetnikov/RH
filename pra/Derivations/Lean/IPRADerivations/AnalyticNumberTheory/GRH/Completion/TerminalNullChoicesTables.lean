import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesProduct

/-! Extract the lists of coupling exponents from the same choice word
that determines the final coefficients. A live walk pays the full
lower order of each coupling in its own degree jump. -/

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
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowChoice (N L M X u j : PTm n) :=
  entry X (chosenSlot N L (digit M u j))
ipra_subst rowChoice

def rowChoiceBody : PTm 2 :=
  let z := fstT (var 1)
  let y := sndT (var 1)
  rowChoice (fstT z) (sndT z) (fstT y) (fstT (sndT y)) (sndT (sndT y)) (var 0)

def chosenTable (N L M X u i : PTm n) :=
  sequence rowChoiceBody i (pairT (pairT N L) (pairT M (pairT X u)))
ipra_subst chosenTable

theorem chosen_table_at (N L M X u i j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] entry (chosenTable N L M X u i) j ≐ rowChoice N L M X u j := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [rowChoiceBody,subst_rowChoice]

def jumpCharge (p E J R v j : PTm n) :=
  le (digit R v j + couplingDegree p (entry E j) (entry J j)) (digit R v (succ j))
ipra_subst jumpCharge

def walkCharges (p E J R v i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    jumpCharge (Syn.shift p) (Syn.shift E) (Syn.shift J) (Syn.shift R) (Syn.shift v) (var 0))
ipra_subst walkCharges [Syn.subst_shift,Syn.shift_subst]

theorem xi_pick_charge (p N A E J B m R v i u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] couplingInputs p N A E m)
    (hu : Γ ⊢[PRAAx] lt u (pw (xiChoices p N J m) i))
    (h : Γ ⊢[PRAAx] neg (xiPick p N A J B m R v i u ≐ scalarZero)) (hj : Γ ⊢[PRAAx] lt j i) :
    let M := xiChoices p N J m
    let L := repeatedCount p J m
    Γ ⊢[PRAAx] jumpCharge p (chosenTable N L M E u i) (chosenTable N L M J u i) R v j := by
  intro M L
  have jump := xi_pick_jump _ _ _ _ _ _ _ _ _ _ _ h hj
  have low := (xi_flat_cutoff p N A J B E L m (jumpSize R v j) (digit M u j)
    hp ha (pick_digit_bound _ _ _ _ hu hj) jump.andE₂.andE₂).andE₁
  unfold jumpCharge
  ipra_rw [chosen_table_at N L M E u i j hj,chosen_table_at N L M J u i j hj]
    using [subst_couplingDegree]
  exact le_congr (.eqRefl _) (eq_add_of_le jump.andE₁.andE₁).eqSymm
    (add_le_add_left _ low)

#print axioms chosen_table_at
#print axioms xi_pick_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

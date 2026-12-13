import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesPath

/-! Index the two choices by a degree path w and a choice word u.
Appending k makes the last jump and the empty path uniform. -/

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
open GaussianRationalFubini (row_body_at row_entry)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFiniteProduct (offset_at)
open RationalSumSegments (sum_congr)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairRouteData (M x N R i k : PTm n) :=
  pairT (pairT M x) (pairT (pairT N R) (pairT i k))
ipra_subst pairRouteData

def pathChoice (f : PTm 3) (M x N R v i u : PTm n) :=
  select (eqb (digit R v zero) zero) scalarZero
    (pickProduct (walkMatrix f) M i u (walkData N R v x))
ipra_subst pathChoice

def pathChoiceMatrix (f : PTm 3) : PTm 3 :=
  let u := var 1
  let w := var 0
  let y := fstT (var 2)
  let z := fstT (sndT (var 2))
  let a := sndT (sndT (var 2))
  let i := fstT a
  let R := sndT z
  pathChoice f (fstT y) (sndT y) (fstT z) R (append R i w (sndT a)) i u

theorem path_choice_at (f : PTm 3) (M x N R i k w u : PTm n) :
    Γ ⊢[PRAAx] inst3 (pathChoiceMatrix f) w u (pairRouteData M x N R i k) ≐
      pathChoice f M x N R (append R i w k) i u := by
  ipra_eval [pairRouteData,pathChoiceMatrix,subst_pathChoice,subst_append]

theorem path_append_target (A N R i k w : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hw : Γ ⊢[PRAAx] lt w (pw R i)) (hk : Γ ⊢[PRAAx] lt k R) :
    let v := append R i w k
    Γ ⊢[PRAAx] pathValue A N R w i k ≐ pathValue A N R v i (digit R v i) := by
  intro v
  unfold pathValue v
  ipra_rw [path_before A N R w i k hr,digit_new R i w k hr hw hk] using [subst_pathOutput]

#print axioms path_choice_at
#print axioms path_append_target

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

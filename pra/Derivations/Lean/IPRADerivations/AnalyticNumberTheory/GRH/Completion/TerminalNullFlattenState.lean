import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenStep

/-! Keep the last degree and the product accumulated along its path.
At step i the value is zero past degree i*N. -/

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
open RationalAlgebra (multiply_congr multiply_commutative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix prefix_zero prefix_succ power)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside product_lookup product subst_product)
open RationalFiniteSum (subst_sum)
open TerminalJetChain (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pathMove : PTm 3 :=
  let x := var 2
  let i := var 0
  let d := digit (fstT (sndT x)) (sndT (sndT x)) i
  pairT d (pathOutput (fstT (fstT x)) (sndT (fstT x)) i (var 1) d)

def pathState (A N B w i : PTm n) :=
  ap2 (rec2 zero pathMove) i (pairT (pairT A N) (pairT B w))
ipra_subst pathState

def pathValue (A N B w i k : PTm n) := pathOutput A N i (pathState A N B w i) k
ipra_subst pathValue

theorem path_state_next (A N B w i : PTm n) :
    let d := digit B w i
    Γ ⊢[PRAAx] pathState A N B w (succ i) ≐ pairT d (pathValue A N B w i d) := by
  intro d
  refine (rec2_succ zero pathMove i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 pathMove i (pathState A N B w i) (pairT (pairT A N) (pairT B w)) ≐ _
  unfold pathValue
  ipra_eval [pathMove,subst_digit,subst_pathOutput]

theorem path_value_outside (A N B w i k : PTm n) (h : Γ ⊢[PRAAx] lt (i*N) k) :
    Γ ⊢[PRAAx] pathValue A N B w i k ≐ scalarZero :=
  select_zero _ _ _ (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 h.wk)))

theorem path_state_zero (A N B w : PTm n) :
    Γ ⊢[PRAAx] pathState A N B w zero ≐ zero := by
  simpa only [pathState,PTm.subst_zero] using rec2_zero (Γ := Γ) zero pathMove (pairT (pairT A N) (pairT B w))

#print axioms path_state_next
#print axioms path_value_outside
#print axioms path_state_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceRegularCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricShell

/-! For the installed atlas a numerator bound suffices.
The point itself witnesses nonnegativity of the observed
target, as its value is a diagonal of a Gram matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum subst_sum termsEqual multiply_body_at sum_multiply)
open GaussianRationalFubini (row column row_entry column_entry row_sum_at column_sum_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open SpreadNeighborSquareShell (trace subst_trace value subst_value)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPositiveRealArithmetic (positive numerator positive_congr)
open SpreadNeighborGramFrame (frame transported)
open SpreadNeighborInverseBound (pull_same)
open SpreadNeighborShellProgram (Parameters parameters marks vectors marks_at vector_at)
open SpreadNeighborShellList (position)
open SpreadNeighborColumn (canonical)
open SpreadNeighborSquareShell (shell)

theorem target_positive {T V W : PTm 2} {O H U M N X L x C : PTm n}
    (hn : Γ ⊢[PRAAx] lt zero N)
    (a : Γ ⊢[PRAAx] frame O H U L N C)
    (e : Γ ⊢[PRAAx] observes (actual T) W O N M x)
    (h : Γ ⊢[PRAAx] shell T V M N X x) :
    Γ ⊢[PRAAx] positive (sum (expected V W) M x) := by
  have r := SpreadMatrixTrace.read (transported (Γ := Γ) H X L N) hn hn
  have s := SpreadMatrixTrace.read (pull_same X a.andE₁) hn hn
  exact positive_congr (r.eqTrans (s.eqSymm.eqTrans (observed_value _ _ _ _ _ _ _ _ hn e h)))
    (SpreadNeighborGramPrice.diagonal (rightMap H X L N N) L hn)

theorem covered {P : Parameters} {T W : PTm 2} {dim : PTm 1}
    {O H U M N C t x X L : PTm n} (b : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hn : Γ ⊢[PRAAx] lt zero N)
    (a : Γ ⊢[PRAAx] frame O H U L N C)
    (e : Γ ⊢[PRAAx] observes (actual T) W O N M (pairT t x))
    (p : Γ ⊢[PRAAx] le (numerator (fstT (sum (expected P.targets W) M (pairT t x)))) C)
    (h : Γ ⊢[PRAAx] shell T P.targets M N X (pairT t x)) :
    let r := position T P.targets M N X (pairT t x)
    Γ ⊢[PRAAx] lt r (inst2 (marks P T dim) t x) ⋏
      inst2 (vectors P T dim) r (pairT t x) ≐ canonical X N := by
  intro r
  have u := SpreadNeighborGramPrice.upper (target_positive hn a e h) p
  have c := coverage _ _ _ _ _ _ _ _ _ _ _ _ hn a e u h
  exact .andI (lt_congr (.eqRefl _) (marks_at _ _ b).eqSymm c.andE₁)
    ((vector_at _ _ _ b).eqTrans c.andE₂)

#print axioms covered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborObservation

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborMetricPayment

/-! A vector on the square shell certifies the sign of its own
zeroth target. Indeed that value is the diagonal of the pulled
Gram matrix. Bounding its numerator then suffices for coverage. -/

set_option autoImplicit false
set_option maxHeartbeats 140000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap)
open GaussianPositiveRealArithmetic (positive numerator positive_congr)
open SpreadOrthogonalProjector (gram adjoint)
open SpreadMatrixTrace (same pre post chain flip read)
open SpreadNeighborSquareShell (shell trace component)
open SpreadNeighborGramFrame (transported)
open SpreadNeighborFiniteGroup (metric Frames)
open SpreadNeighborColumn (canonical)
open SpreadNeighborShellProgram (Parameters parameters marks vectors covered)
open SpreadNeighborShellList (position)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem target_positive {T V : PTm 2} {H M N X L x : PTm n}
    (hm : Γ ⊢[PRAAx] lt zero M) (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] same (trace T zero x) (gram H L N) N N)
    (h : Γ ⊢[PRAAx] shell T V M N X x) :
    Γ ⊢[PRAAx] positive (inst2 V zero x) := by
  have e := chain (transported H X L N) (pre (adjoint X N N) N (post X N (flip f)))
  exact positive_congr ((read e hn hn).eqTrans (component h hm))
    (SpreadNeighborGramPrice.diagonal (rightMap H X L N N) L hn)

theorem coverage {P : Parameters} {T : PTm 2} {F : Frames} {dim : PTm 1}
    {M N C t x X L : PTm n} (a : Γ ⊢[PRAAx] parameters P dim M N C x)
    (hm : Γ ⊢[PRAAx] lt zero M) (hn : Γ ⊢[PRAAx] lt zero N)
    (f : Γ ⊢[PRAAx] metric F T L N C t x)
    (p : Γ ⊢[PRAAx] le (numerator (fstT (inst2 P.targets zero (pairT t x)))) C)
    (h : Γ ⊢[PRAAx] shell T P.targets M N X (pairT t x)) :
    let r := position T P.targets M N X (pairT t x)
    Γ ⊢[PRAAx] lt r (inst2 (marks P T dim) t x) ⋏
      inst2 (vectors P T dim) r (pairT t x) ≐ canonical X N :=
  covered a hm hn f.andE₂ (SpreadNeighborGramPrice.upper (target_positive hm hn f.andE₂.andE₁ h) p) h

#print axioms coverage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborMetricProgram

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourceRows

/-! One source identity at a grid covering every input word suffices for the determinant rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open ReplayLinear (gridWidth)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

/-- Cover the original input grid and every radix word, and reserve one
additional factor for the recovery of the output coefficients. -/
def sourceGrid (b T d W : PTm 1) :=
  gridWidth a b T d + (pw (succ d) (volume a.Q b a.m) + (d + succ W))

theorem source_grid_words (b T d W : PTm 1) :
    Γ ⊢[PRAAx] le (pw (succ d) (volume a.Q b a.m)) (sourceGrid a b T d W) :=
  le_trans (le_add_right _ _) (le_add_left _ _)

theorem source_grid_precision (b T d W H D : PTm 1) :
    let J := sourceGrid a b T d W
    Γ ⊢[PRAAx] le (VectorGrid.depth d W zero)
      (succ (succ (H + VectorGrid.depth (succ H + D) J zero))) := by
  intro J
  have h : Γ ⊢[PRAAx] le (d + succ W) J := le_trans (le_add_left _ _) (le_add_left _ _)
  exact le_trans (output_precision H D d W J h) (le_trans (le_succ_self _) (le_succ_self _))

def sourceExpansion (Ω : Set (Fm PTm 1)) (P b d J D : PTm 1) (G : PTm 2) : Prop :=
  ∃ s : SourceTerms, s.admissible a b d ∈ Ω ∧ s.represents a b D d J G ∈ Ω ∧
    s.evaluates a P b d J ∈ Ω

theorem rows_of_expansion (H b T S Y r D : PTm 1) (G : PTm 2)
    (hp : prime a.p ∈ theory M x) (perm : a.permutation ∈ theory M x) :
    let d := traceHeightSum Y r r
    let W := outputWidth a.Q b a.m d (slotTerms b S Y r)
    let J := sourceGrid a b T d W
    let F := jetFunctional d (volume a.Q b a.m) G
    let P := H + VectorGrid.depth (succ H + guardDigits a.p F J) J zero
    sourceExpansion a (theory M x) (succ P) b d J D G →
      sourceRows a (theory M x) (succ P) b S Y r J D G := by
  intro d W J F P expansion
  obtain ⟨s,ok,src,ev⟩ := expansion
  refine ⟨s,ok,src,?_⟩
  intro i hi _live _deg l hl
  have nil : Uses (theory M x) [] := by simp [Uses]
  have u := prepend hi (prepend hl (prepend ok (prepend ev nil)))
  have ctx := prepend hp (prepend perm u)
  apply close (maximal M x) ctx
  exact matches_of_evaluates a s (succ P) b d J W i l (item ctx 0) (item ctx 1) (item ctx 3)
    (output_label _ _ _ _ _ _ (item ctx 2)) (output_room _ _ _ _ _)
    (source_grid_precision a b T d W H (guardDigits a.p F J)) (item ctx 4) (item ctx 5)

#print axioms source_grid_words
#print axioms source_grid_precision
#print axioms rows_of_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

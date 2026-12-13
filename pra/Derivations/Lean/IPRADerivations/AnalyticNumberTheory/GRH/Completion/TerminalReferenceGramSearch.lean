import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramExpansion

/-! The bounded diagram search provides a rational filling
matrix of full column rank. Its row count and entry bound
are computed from the same accepted output. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRankRowBound (rank_le_rows)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalFillingDiagramGrid (identityMatrix diagram_grid_expansion markedRowsValid)
open TerminalFillingGridReverse (coefficient_reverse_of_grid)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalGeneratorFilling (filling)
open TerminalIntegralCoefficientCertificate (diagramCertificateBit)
open TerminalIntegralCertificateSearch (diagramSearch boundedCertificate diagram_search_of_exists
  diagram_search_accepted subst_diagramSearch)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagram (D P a d N A B : PTm n) :=
  literal (sndT (diagramSearch D P a d N A B)) (retainedFillingCount D d) N

ipra_subst diagram [subst_literal,subst_retainedFillingCount,subst_diagramSearch]

theorem marked_rank (D P a d N U Z : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d N)
    (h : Γ ⊢[PRAAx] diagramCertificateBit D P a d N U Z ≐ one) :
    let b := retainedFillingCount D d
    Γ ⊢[PRAAx] rank (matrix (literal Z b N) b N) b N ≐ N := by
  have rev := coefficient_reverse_of_grid _ _ _ a d _ N (diagram_grid_expansion D P a d N hv hp)
  unfold diagramCertificateBit at h
  dsimp only at rev h
  exact expanded_rank U Z (identityMatrix D P d N) _ _ _ _ _ h rev

theorem search_result (D P a d N A B : PTm n)
    (hv : Γ ⊢[PRAAx] fillingValid D d) (hp : Γ ⊢[PRAAx] markedRowsValid D P d N)
    (h : Γ ⊢[PRAAx] boundedCertificate D P a d N A B) :
    let b := retainedFillingCount D d
    let F := diagram D P a d N A B
    Γ ⊢[PRAAx] le N b ⋏ filling F b N (budget F b N) ⋏ rank (matrix F b N) b N ≐ N := by
  intro b F
  have test := diagram_search_accepted D P a d N A B (diagram_search_of_exists _ _ _ _ _ _ _ h)
  have rk := marked_rank D P a d N _ _ hv hp test.andE₂.andE₂
  exact .andI (le_congr rk (.eqRefl _) (rank_le_rows (matrix F b N) b N))
    (.andI (filling_bound F b N) rk)

#print axioms marked_rank
#print axioms search_result

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

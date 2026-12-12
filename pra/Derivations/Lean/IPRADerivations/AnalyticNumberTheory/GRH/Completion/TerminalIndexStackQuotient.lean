import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexEntryQuotient

/-! A rectangular table of polynomial quotients supplies the trace
stack congruence. A single common degree bound suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMonicExactEmbeddingCap (polynomial subst_polynomial)
open RationalPolynomialGaussianEmbedding (coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowWitness (F m A B d k W w i : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift k) ⟶
  length (cell (Syn.shift W) (Syn.shift i) (var 0)) ≐ succ (Syn.shift w) ⋏
  difference (polynomial (Syn.shift F) (Syn.shift m))
    (coefficients (cell (Syn.shift A) (Syn.shift i) (var 0)) (succ (Syn.shift d)))
    (coefficients (cell (Syn.shift B) (Syn.shift i) (var 0)) (succ (Syn.shift d)))
    (cell (Syn.shift W) (Syn.shift i) (var 0)))

theorem stack (F m A B d h k W w : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (src : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift h) ⟶
      rowWitness (Syn.shift F) (Syn.shift m) (Syn.shift A) (Syn.shift B) (Syn.shift d)
        (Syn.shift k) (Syn.shift W) (Syn.shift w) (var 0))) :
    Γ ⊢[PRAAx] entries F m A B d h k := by
  unfold entries line
  ipra_enter [hi] with [hm] using [subst_image,subst_cell]
  have e := src.allOpen.wk.impE hi
  ipra_enter [hj] with [hm] using [subst_image,subst_cell]
  have v := e.allOpen
  simp only [List.map_cons,List.map_map,Fm.shift,subst_lt,Syn.shift] at v
  have g := v.wk.impE hj
  exact image_of_difference _ _ _ _ _ _ _ _ hm g.andE₁ g.andE₂

#print axioms stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexResidues

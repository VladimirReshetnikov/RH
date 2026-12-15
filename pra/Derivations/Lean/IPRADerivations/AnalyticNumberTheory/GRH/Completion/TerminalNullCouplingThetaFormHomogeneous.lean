import IPRADerivations.Algebra.FiniteSeries.HomogeneousForms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeWord

/-! Each row of the network gives a homogeneous linear form on valid
exponent words. The matrix, modulus and truncation degree are arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_variable_support (p I d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p I (wordLength d L)
      (packedVariable p I d L u) := by
  unfold packedVariable
  exact word_monomial_support _ _ _ _ _ _ _
    (.impI (MinorSubst.degree_word_power _ _ _ .hyp0 hu.wk))

theorem packed_variable_homogeneous (p I d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] wordHomogeneous p I d L one (packedVariable p I d L u) := by
  unfold packedVariable
  exact word_monomial_homogeneous _ _ _ _ _ _ _
    (.impI (MinorSubst.degree_word_power _ _ _ .hyp0 hu.wk))

theorem network_form_support (p I R S d L M h : PTm n) :
    Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) p I (wordLength d L)
      (networkForm p I R S d L M h) := by
  unfold networkForm
  refine linear_form_support _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_wordLength,subst_variableTable]
  ipra_scope u sh Δ shifting [p,I,d,L]
  ipra_rw [variable_at p' I' d' L' u hu] using [subst_jetSupport]
  exact packed_variable_support _ _ _ _ _ hu

theorem network_form_homogeneous (p I R S d L M h : PTm n) :
    Γ ⊢[PRAAx] wordHomogeneous p I d L one (networkForm p I R S d L M h) := by
  unfold networkForm
  refine linear_form_homogeneous _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hu] using [subst_variableTable]
  ipra_scope u sh Δ shifting [p,I,d,L]
  ipra_rw [variable_at p' I' d' L' u hu] using [subst_wordHomogeneous]
  exact packed_variable_homogeneous _ _ _ _ _ hu

#print axioms packed_variable_support
#print axioms packed_variable_homogeneous
#print axioms network_form_support
#print axioms network_form_homogeneous

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

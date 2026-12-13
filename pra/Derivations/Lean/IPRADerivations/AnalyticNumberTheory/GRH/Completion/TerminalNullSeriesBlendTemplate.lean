import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendAlign

/-! Assign the combined coefficient to the template only when it
is nonzero, so a cancellation leaves no replay requirements. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalFiniteSum (subst_sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalArithmetic (select subst_select select_zero select_one)
open TerminalJetExponential (add_zero_right multiply_zero_left multiply_zero_right)
open RationalAlgebra (add_congr add_commutative)
open RationalFiniteSum (sum_well_formed)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def templatePack (b c : PTm n) :=
  select (eqb c scalarZero) (reweight b c) emptyPack
ipra_subst templatePack

theorem template_zero (b c : PTm n) (hz : Γ ⊢[PRAAx] c ≐ scalarZero) :
    Γ ⊢[PRAAx] templatePack b c ≐ emptyPack :=
  select_one _ _ _ (eqb_of_eq hz)

theorem template_live (b c : PTm n) (hz : Γ ⊢[PRAAx] neg (c ≐ scalarZero)) :
    Γ ⊢[PRAAx] templatePack b c ≐ reweight b c :=
  select_zero _ _ _ (eqb_of_ne hz)

theorem template_term (p R D b c : PTm n) :
    Γ ⊢[PRAAx] powerTerm p R D (templatePack b c) ≐ multiply c (blendFactor p R D b) := by
  ipra_cases (eq_or_ne c scalarZero) as [z,nz]
  · ipra_rw [template_zero b c z,z] using [subst_powerTerm,subst_multiply]
    exact (empty_pack_term _ _ _).eqTrans (multiply_zero_left _).eqSymm
  ipra_rw [template_live b c nz] using [subst_powerTerm]
  exact reweight_term _ _ _ _ _

def templateTable (f : PTm 3) (B r H t : PTm n) := sequence
  (templatePack (entry (fstT (var 1)) (var 0))
    (columnScalar f (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))) H (pairT B (pairT r t))
ipra_subst templateTable

theorem template_at (f : PTm 3) (B r H t j : PTm n) (hj : Γ ⊢[PRAAx] lt j H) :
    Γ ⊢[PRAAx] entry (templateTable f B r H t) j ≐
      templatePack (entry B j) (columnScalar f r t j) := by
  refine (sequence_decode _ hj).eqTrans ?_
  ipra_eval [subst_templatePack,subst_entry,subst_columnScalar]

#print axioms template_zero
#print axioms template_live
#print axioms template_term
#print axioms template_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

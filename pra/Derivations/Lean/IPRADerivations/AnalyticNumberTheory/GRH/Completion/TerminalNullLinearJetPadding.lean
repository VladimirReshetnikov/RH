import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetTrim

/-! Extend a powered jet computed on distinct source words to the
common table width, provided every extra direction weight vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (series residue subst_residue)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem trim_source_pullback (g : Generated M x) (Y G C m Q N d i : PTm 1) (F : PTm 2)
    (K J : PTm 1) (hk : le K J ∈ theory M x)
    (tail :
      let U := volume Q N m
      let A := directionKernel Y G C m Q N (succ d) i
      ∀ j : PTm 1, lt j J ∈ theory M x → le K j ∈ theory M x →
        (pullbackEntry d U A (d * pw (succ d) U) j ≐ scalarZero) ∈ theory M x) :
    (sourcePullback Y G C m Q N d i F J ≐ sourcePullback Y G C m Q N d i F K) ∈ theory M x := by
  let R := directionWeights Y G C m Q N d i
  have h : vanishesAfter R K J (var 0) ∈ theory M x := by
    unfold vanishesAfter
    rw [all_iff g]
    simp only [R,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_le,subst_inst2,subst_scalarZero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,direction_weights_at]
    exact tail
  have ctx := prepend h (prepend hk (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx (trim_pairing R F K J (var 0) (item ctx 0) (item ctx 1))

theorem extend_powered_pullback (g : Generated M x) (a : FamilyNetwork 1)
    (Y G C m N d i : PTm 1) (F : PTm 2) (K J D I P : PTm 1)
    (hk : le K J ∈ theory M x)
    (tail :
      let U := volume a.Q N m
      let A := directionKernel Y G C m a.Q N (succ d) i
      ∀ j : PTm 1, lt j J ∈ theory M x → le K j ∈ theory M x →
        (pullbackEntry d U A (d * pw (succ d) U) j ≐ scalarZero) ∈ theory M x)
    (h : a.poweredCoefficient D I (theory M x) P (sourcePullback Y G C m a.Q N d i F K)) :
    a.poweredCoefficient D I (theory M x) P (sourcePullback Y G C m a.Q N d i F J) := by
  have e := trim_source_pullback g Y G C m a.Q N d i F K J hk tail
  obtain ⟨L,t,rows,read⟩ := h
  refine ⟨L,t,rows,?_⟩
  have ctx := prepend e (prepend read (by simp [Uses] : Uses (theory M x) []))
  exact close (maximal M x) ctx ((item ctx 0).eqTrans (item ctx 1))

#print axioms trim_source_pullback
#print axioms extend_powered_pullback

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

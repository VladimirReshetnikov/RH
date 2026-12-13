import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryDominantCutoff

/-! An equality on the query coordinate can be tested just at generators with dominant cutoffs. Compactness supplies a single bound. Substituting the pair of that bound and the original query then removes the cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open NearRowsCofinal (cutoffCoordinate)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)

variable {Γ : List (Fm PTm 1)}

private theorem unpair (u k : PTm 1) :
    Γ ⊢[PRAAx] scalarAt (queryBound u) (pairT k (var 0)) ≐ u := by
  have id : scalarAt u (var 0 : PTm 1) = u := by
    have η : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
      funext i
      fin_cases i
      rfl
    simp only [scalarAt,η,Syn.subst_id]
  refine Prf.eqTrans ?_ (show Γ ⊢[PRAAx] scalarAt u (var 0) ≐ u by rw [id]; exact .eqRefl _)
  simp only [queryBound,scalarAt,Syn.subst_subst,subst_sndT,Syn.subst_var]
  change Γ ⊢[PRAAx] scalarAt u (sndT (pairT k (var 0))) ≐ scalarAt u (var 0)
  ipra_congr (scalarAt u (var 0) : PTm 1) with [snd_pair k (var 0)] using [subst_scalarAt]

theorem query_of_threshold (s t k : PTm 1)
    (h : [zero ≐ zero,le (queryBound k) cutoffCoordinate] ⊢[PRAAx] queryBound s ≐ queryBound t) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] s ≐ t := by
  have p : ([] : List (Fm PTm 1)) ⊢[PRAAx]
      le (queryBound k) cutoffCoordinate ⟶ zero ≐ zero ⟶ queryBound s ≐ queryBound t :=
    .impI (.impI h)
  have q := LeanProofs.IPRA.inst (Γ := []) p (fun _ => pairT k (var 0))
  simp only [Fm.subst_imp,Fm.subst_eq,subst_le,PTm.subst_zero,cutoffCoordinate,subst_fstT,
    Syn.subst_var] at q
  have bound := le_congr (unpair (Γ := []) k k).eqSymm (fst_pair k (var 0)).eqSymm (le_refl _)
  exact (unpair s k).eqSymm.eqTrans (((q.impE bound).impE (.eqRefl _)).eqTrans (unpair t k))

theorem query_reflection (s t : PTm 1)
    (h : ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
      M.tm.Holds (queryBound s ≐ queryBound t) ![x]) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] s ≐ t := by
  letI : Inhabited (PTm 1) := ⟨zero⟩
  obtain ⟨k,prf⟩ := TerminalHenkin.uniform (zero ≐ zero) (queryBound s ≐ queryBound t)
    cutoffCoordinate queryBound directed (.qf trivial) (.qf trivial) (by
      intro M x _ high
      have dom : dominates M x := high
      exact reflect M x trivial (h (hull M x) (point M x) (generated M x) dom.down))
  exact query_of_threshold s t k prf

#print axioms query_of_threshold
#print axioms query_reflection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

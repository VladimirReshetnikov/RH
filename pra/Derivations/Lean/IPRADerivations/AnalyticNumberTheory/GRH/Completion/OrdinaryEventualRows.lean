import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualTransfer

/-! Shift the lower dyadic exponent past a bound computed from the datum. The diagonal estimate alone suffices. Specializing its contour at the doubled cutoff supplies the second root exclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open RHContourTailGrid (x)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff unitContext)

def eventualNear (y : PTm 1) (k : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  [r.cofinalGuard r.tailOrder, le (scalarAt k (sndT (var 0))) cutoffCoordinate] ⊢[PRAAx]
    TerminalContext.nearRow r.movingInputs (movingOrder r.tailOrder)

theorem unconditional_integers_of_eventual (y : PTm 1) (k : PTm 1) (near : eventualNear y k) :
    ([] : List (Fm PTm 1)) ⊢[PRAAx] integerRange y (Path.tailIndex cutoff y + scalarAt k x) := by
  let j := Path.tailIndex cutoff y
  exact eventual_transfer (ordinary y) (Path.chosen cutoff y (j + scalarAt k x)) cutoff y (j + scalarAt k x) k
    (le_add_left _ _) (le_add_right _ _) (shifted_dyadic j (scalarAt k x)) near

theorem integers_of_eventual (y : PTm 1) (k : PTm 1) (near : eventualNear y k) :
    unitContext ⊢[PRAAx] integerRange y (Path.tailIndex cutoff y + scalarAt k x) :=
  (unconditional_integers_of_eventual y k near).wk

open CutTransferFinal (rh_of_high_stage_cut)
open OrdinaryInvolutionContourEndpoint (length_paid)
open OrdinaryInvolutionMellinTable (table_length)
open OrdinaryInvolutionUnitEndpoint (clearContour subst_clearContour clear_contour clear_at_smaller cut_of_contour)
open RHRootGuardEndpoint (cutoff_le_double)

/-- The query with `y=N` supplies a contour without assuming the RH range guards. -/
private theorem diagonal_contour {j : PTm 1}
    (range : ([] : List (Fm PTm 1)) ⊢[PRAAx] integerRange cutoff j) :
    ∃ L S X U, ([] : List (Fm PTm 1)) ⊢[PRAAx] clearContour cutoff cutoff L S X U := by
  have hn : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) cutoff := le_add_left _ _
  let s := Path.chosen cutoff cutoff j
  let r := (s.actual cutoff cutoff).rule
  let a := r.plan cutoff cutoff
  let w := r.window cutoff cutoff
  let v := a.model (r.polynomial cutoff cutoff)
  have h := Path.of_integers cutoff cutoff j hn range
  have data := s.estimates cutoff cutoff (s.germ cutoff cutoff j) hn h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂
  have analytic := OrdinaryInvolutionVertexEndpoint.upper r cutoff cutoff hn
    data.andE₁ data.andE₂.andE₁ data.andE₂.andE₂
  exact ⟨a.L,v.S,v.X,v.U,clear_contour cutoff cutoff a.L a.k r.K r.κ (r.polynomial cutoff cutoff)
    a.B hn a.length_paid a.late (table_length r.g w r.size r.x r.p r.B) analytic⟩

/-- Evaluate the already proved count statement at `t' = N+t`, so `t'+100=2N`.
Only the four contour terms have to be reindexed. -/
private theorem doubled_contour {L S X U : PTm 1}
    (h : ([] : List (Fm PTm 1)) ⊢[PRAAx] clearContour cutoff cutoff L S X U) :
    ∃ l s x u, unitContext ⊢[PRAAx] clearContour cutoff (two*cutoff) l s x u := by
  let σ : Fin 1 → PTm 1 := fun _ => cutoff+var 0
  have read := inst (Γ := unitContext) h σ
  rw [subst_clearContour] at read
  have twice : unitContext ⊢[PRAAx] Syn.subst σ cutoff ≐ two*cutoff := by
    change unitContext ⊢[PRAAx] Syn.subst σ (var 0+num 100) ≐ two*(var 0+num 100)
    rw [PTm.subst_add,Syn.subst_var,PTm.subst_num]
    change unitContext ⊢[PRAAx] (var 0+num 100)+var 0+num 100 ≐ two*(var 0+num 100)
    ipra_ring
  refine ⟨Syn.subst σ L,Syn.subst σ S,Syn.subst σ X,Syn.subst σ U,
    clear_at_smaller cutoff_le_double ?_⟩
  ipra_transport read with [twice] using [subst_clearContour]

/-- A single unconditional derivation for the diagonal query gives both high
stage cuts. At the doubled input retain the height and lower only the resolution. -/
theorem rh_of_integer_at_cutoff {j : PTm 1}
    (range : ([] : List (Fm PTm 1)) ⊢[PRAAx] integerRange cutoff j) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  obtain ⟨L,S,X,U,h⟩ := diagonal_contour range
  obtain ⟨l,s,x,u,g⟩ := doubled_contour h
  have hn : unitContext ⊢[PRAAx] le (num 100) cutoff := le_add_left _ _
  exact rh_of_high_stage_cut L l (length_paid cutoff cutoff L h.andE₁.wk)
    (length_paid cutoff (two*cutoff) l g.andE₁) (cut_of_contour hn hn h.wk)
    (cut_of_contour hn (le_trans hn cutoff_le_double) g)

theorem rh_of_eventual_at_cutoff (first : ∃ k, eventualNear cutoff k) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  obtain ⟨k,h⟩ := first
  exact rh_of_integer_at_cutoff (unconditional_integers_of_eventual cutoff k h)

#print axioms rh_of_integer_at_cutoff
#print axioms rh_of_eventual_at_cutoff

theorem rh_of_eventual_rows (first : ∃ k, eventualNear cutoff k)
    (second : ∃ k, eventualNear (two*cutoff) k) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH := by
  obtain ⟨j,a⟩ := first
  obtain ⟨k,b⟩ := second
  exact rh_of_integer_ranges _ _ (integers_of_eventual cutoff j a)
    (integers_of_eventual (two*cutoff) k b)

#print axioms integers_of_eventual
#print axioms rh_of_eventual_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

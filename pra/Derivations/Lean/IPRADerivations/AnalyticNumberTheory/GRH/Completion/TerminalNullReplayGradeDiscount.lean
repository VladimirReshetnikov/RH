import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetPair

/-! Separate the two row charges in the expense of a paired direction.
The remaining slot grades retain only the frame costs. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell)
open GradeBudget (tariffs opposite item labels partner earned expense item_bound
  grade_slot expense_atom both_ends)

private theorem split_expense (q V D I x y j k : PTm n) :
    Γ ⊢[PRAAx] q * (I*x + V*D*j) + (I*y + V*D*k) ≐
      q * (I*x + V*zero*j) + (I*y + V*zero*k) + V*D*(q*j+k) := by
  ipra_ring

/-- Split off the two charges at the actual row of an arbitrary tariff
table W, given any grade g covered by the total expense. -/
theorem flag_discount (a : FamilyNetwork n) (b D I u w W g : PTm n)
    (perm : Γ ⊢[PRAAx] a.permutation) (hu : Γ ⊢[PRAAx] lt u a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] GradeBudget.fits b w)
    (bound : Γ ⊢[PRAAx] le g (expense (labels a b W D I) (item a b u w))) :
    let v := item a b u w
    let G := labels a b W zero I
    let s := dirSite w
    let t := partner a u s
    let c := pw a.p (entry a.edges u)*cell (entry W s) (succ (dirHeight w)) (dirRow w) +
      cell (entry W t) (succ (partnerHeight w)) (dirRow w)
    Γ ⊢[PRAAx] le g (expense G v + pw a.p a.J*D*c) := by
  intro v G s t c
  have hs := hw.andE₁
  have ht := (both_ends a s u perm hs hu).andE₁
  have hk := hw.andE₂.andE₂.andE₁
  have hj := hw.andE₂.andE₂.andE₂.andE₂.andE₁
  have hh := fit.andE₁
  have hg := fit.andE₂.andE₁
  have hi := fit.andE₂.andE₂
  have src := fun L => grade_slot a.Q b (MinorBudget.rows a) W I (pw a.p a.J*L)
    s _ _ _ hs hh hk hi
  have tgt := fun L => grade_slot a.Q b (MinorBudget.rows a) W I (pw a.p a.J*L)
    t _ _ _ ht hg hj hi
  refine le_congr (.eqRefl _) ?_ bound
  refine (expense_atom _ _ _ _).eqTrans ((congrAdd (congrMul (.eqRefl _) (src D)) (tgt D)).eqTrans ?_)
  refine Prf.eqTrans ?_ (congrAdd ((expense_atom _ _ _ _).eqTrans
    (congrAdd (congrMul (.eqRefl _) (src zero)) (tgt zero))).eqSymm (.eqRefl _))
  exact split_expense _ _ _ _ _ _ _ _

theorem discount (a : FamilyNetwork n) (b D I u w : PTm n)
    (hb : Γ ⊢[PRAAx] le b a.N) (perm : Γ ⊢[PRAAx] a.permutation) (hu : Γ ⊢[PRAAx] lt u a.r)
    (hw : Γ ⊢[PRAAx] indicesAdmissible a.Q a.N a.degree w) (fit : Γ ⊢[PRAAx] GradeBudget.fits b w) :
    let W := tariffs a (opposite a) b
    let v := item a b u w
    let G := labels a b W zero I
    let s := dirSite w
    let t := partner a u s
    let c := pw a.p (entry a.edges u)*cell (entry W s) (succ (dirHeight w)) (dirRow w) +
      cell (entry W t) (succ (partnerHeight w)) (dirRow w)
    Γ ⊢[PRAAx] le (earned a D I u w) (expense G v + pw a.p a.J*D*c) :=
  flag_discount a b D I u w (tariffs a (opposite a) b) (earned a D I u w) perm hu hw fit
    (item_bound a b D I u w hb perm hu hw fit).andE₂

#print axioms flag_discount
#print axioms discount

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

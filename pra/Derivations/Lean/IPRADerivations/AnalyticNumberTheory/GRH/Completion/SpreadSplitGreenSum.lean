import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenWeight
import IPRADerivations.Core.SumTactics

/-! Sum the squared degrees in the selected list. Only
pointwise inequalities enter the bounded induction. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def total (T : PTm 2) (j x : PTm n) := ap2 (sumF (T*T)) j x
ipra_subst total [subst_ap2]

def degrees (T : PTm 2) (j x G U F : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift j) ⟶
    le (Syn.shift G) (inst2 T (var 0) (Syn.shift x)*Syn.shift U*Syn.shift F))

theorem contribution (T : PTm 2) (p r k s j x : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) :
    let N := dimension r k
    let B := pw p N
    let G := survivors p N s
    (Γ ⊢[PRAAx] degrees T j x G (pw (staircase p N) s) (pw B s)) →
    (Γ ⊢[PRAAx] le (G*(j*pw (monus p N) s)) (total T j x*pw (p*B) s)) := by
  intro N B G h
  unfold total G B N
  ipra_sum_lin on j [hi] with [hp,hn,hs] using [subst_survivors,subst_dimension]
  have a := h.allOpen.wk.impE hi
  simp only [G,B,N,Syn.shift,subst_survivors,subst_staircase,subst_dimension,pw,subst_ap2] at a
  have b := weight _ _ _ _ _ hp hn hs a
  exact b

#print axioms contribution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

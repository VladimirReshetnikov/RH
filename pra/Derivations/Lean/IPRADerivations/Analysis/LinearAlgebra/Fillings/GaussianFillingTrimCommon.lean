import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRotationValue
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrim

/-! # Removing several common rows

Before depth p, a positive target column that does not drop from
its source must be taller than p. Hence it remains nonempty after
one further deletion, as required by the rotation of initial rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingProductAction (height subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D C d p j k h H : PTm n}

def shortDrop (D C d p : PTm n) :=
  let h := height (entry (Syn.shift D) (var 0))
  let H := height (entry (Syn.shift C) (var 0))
  Fm.all (lt (var 0) (Syn.shift d) ⟶ le one h ⟶ le h (Syn.shift p) ⟶ lt h H)

ipra_subst shortDrop [subst_height,subst_entry]

theorem shortDrop_at (drop : Γ ⊢[PRAAx] shortDrop D C d p) (hk : Γ ⊢[PRAAx] lt k d) :
    let h := height (entry D k)
    Γ ⊢[PRAAx] le one h ⟶ le h p ⟶ lt h (height (entry C k)) := by
  dsimp only
  ipra_elim drop at k with [hk] using [shortDrop,subst_height,subst_entry]

private theorem trim_le (j : PTm n) (e : Γ ⊢[PRAAx] le h H) :
    Γ ⊢[PRAAx] le (monus h j) (monus H j) :=
  Order.monus_le_of_le_add (le_trans e (Common.le_add_monus H j))

private theorem trim_lt (a : Γ ⊢[PRAAx] le j h) (e : Γ ⊢[PRAAx] lt h H) :
    Γ ⊢[PRAAx] lt (monus h j) (monus H j) :=
  le_congr (Common.monus_succ_of_le a) (.eqRefl _) (trim_le j e)

theorem trim_common_step (drop : Γ ⊢[PRAAx] le one h ⟶ le h p ⟶ lt h H)
    (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] commonStep (monus h (succ j)) (monus h j) (monus H (succ j)) (monus H j) := by
  ipra_cases lt_or_le j h as [active,empty] with [drop,hj]
  · refine .orI₂ (.andI (Common.monus_succ_of_lt active) ?_)
    ipra_cases lt_or_le h H as [moved,kept] with [active,drop,hj]
    · exact .orI₁ (.andI (trim_lt (le_of_lt active) moved) (trim_lt active moved))
    · refine .orI₂ (.andI (trim_le j kept) (.andI (trim_le (succ j) kept) ?_))
      have pos := le_trans (Common.one_le_succ j) active
      have tall : _ ⊢[PRAAx] lt p h :=
        .orE (lt_or_le p h) Prf.hyp0 (le_lt_absurd _ kept.wk ((drop.impE pos).wk.impE Prf.hyp0))
      exact Common.one_le_monus_of_lt _ _ (lt_of_le_of_lt hj tall)
  · exact .orI₁ empty

theorem trim_common (drop : Γ ⊢[PRAAx] shortDrop D C d p) (hj : Γ ⊢[PRAAx] lt j p) :
    Γ ⊢[PRAAx] commonRows (trim D d (succ j)) (trim D d j) (trim C d (succ j)) (trim C d j) d := by
  unfold commonRows
  ipra_enter [hk] with [drop,hj] using [subst_shortDrop,subst_commonStep,subst_trim,subst_height,subst_entry]
  ipra_scope k sh Δ shifting [D,C,j]
  ipra_rw [trim_height D' (succ j') hk,trim_height D' j' hk,trim_height C' (succ j') hk,
    trim_height C' j' hk] using [subst_commonStep]
  exact trim_common_step (shortDrop_at drop hk) hj

#print axioms subst_shortDrop
#print axioms shortDrop_at
#print axioms trim_common_step
#print axioms trim_common

end LeanProofs.IPRA.Analysis.GaussianFillingBranch

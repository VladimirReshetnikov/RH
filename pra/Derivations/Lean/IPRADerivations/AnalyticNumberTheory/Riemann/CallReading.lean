import IPRADerivations.AnalyticNumberTheory.Riemann.AggregateReading

/-! Read four- and six-argument primitive recursive calls and evaluate selection terms in the packet language. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)} {ctx : List String}

/-! ## Four-argument calls -/

abbrev four {α : Type} (a b c d : α) : Fin 4 → α := Fin.cases a (three b c d)

theorem casesFour (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem readCall4 (g : PR 4) {a b c d : E ctx} {w} {x y z u : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z)
    (hd : Reads (Γ := Γ) d w u) :
    Reads (Γ := Γ) (call g [a, b, c, d]) w (app g (four x y z u)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesFour i with e | e | e | e <;> subst i <;>
    first | exact ha | exact hb | exact hc | exact hd

/-! ## Six-argument calls -/

abbrev six {α : Type} (a b c d e f : α) : Fin 6 → α := Fin.cases a (five b c d e f)

theorem casesSix (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

theorem readCall6 (g : PR 6) {a b c d t s : E ctx} {w} {x y z u r q : PTm k}
    (ha : Reads (Γ := Γ) a w x) (hb : Reads (Γ := Γ) b w y) (hc : Reads (Γ := Γ) c w z)
    (hd : Reads (Γ := Γ) d w u) (ht : Reads (Γ := Γ) t w r) (hs : Reads (Γ := Γ) s w q) :
    Reads (Γ := Γ) (call g [a, b, c, d, t, s]) w (app g (six x y z u r q)) := by
  refine (PRA.comp g _ _).eqTrans (congrApp g ?_)
  intro i; rcases casesSix i with e | e | e | e | e | e <;> subst i <;>
    first | exact ha | exact hb | exact hc | exact hd | exact ht | exact hs

theorem subst_six {m : Nat} (σ : Fin k → PTm m) (f : PR 6) (a b c d e g : PTm k) :
    Syn.subst σ (app f (six a b c d e g)) =
      app f (six (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d)
        (Syn.subst σ e) (Syn.subst σ g)) := by
  simp only [five, subst_counter_app, subst_counter_args]

/-! ## Selection terms -/

theorem ite_of_succ {s q X Y : PTm k} (h : Γ ⊢[PRAAx] s ≐ succ q) :
    Γ ⊢[PRAAx] sg s * X + monus (succ zero) s * Y ≐ X :=
  weighted_select_left ((Common.congrSg h).eqTrans (sg_succ _))
    ((congrMonus (.eqRefl _) h).eqTrans ((succ_monus_succ _ _).eqTrans (zero_monus _)))

theorem ite_of_zero {s X Y : PTm k} (h : Γ ⊢[PRAAx] s ≐ zero) :
    Γ ⊢[PRAAx] sg s * X + monus (succ zero) s * Y ≐ Y :=
  weighted_select_right ((Common.congrSg h).eqTrans sg_zero) ((congrMonus (.eqRefl _) h).eqTrans (monus_zero _))

theorem ite_le {s X Y C : PTm k} (hX : Γ ⊢[PRAAx] le X C) (hY : Γ ⊢[PRAAx] le Y C) :
    Γ ⊢[PRAAx] le (sg s * X + monus (succ zero) s * Y) C := by
  refine .orE (zero_or_succ s) ?_ ?_
  · exact le_congr (ite_of_zero Prf.hyp0).eqSymm (.eqRefl _) hY.wk
  · exact le_congr (ite_of_succ Prf.hyp0).eqSymm (.eqRefl _) hX.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFour

/-! Reduce one simultaneous box solution to a zero of every
scalar phase, then pay every selected channel of conductor two.
The box radius and witness can be chosen independently of y. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open SpreadNeighborBox (packing residueBody silent subst_packing)
open Rank (symmetricForms subst_symmetricForms)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def hitAt (B : Data) (q R w y : PTm n) :=
  ap2 (sumF (residueBody B.T B.V)) (inst1 B.F y) (packing (inst1 B.D y) R q w y) ≐ zero

def dyadic (B : Data) (R w y : PTm n) :=
  symmetricForms B.T (inst1 B.D y) (inst1 B.F y) y ⋏ hitAt B two R w y

ipra_subst hitAt [subst_packing]
ipra_subst dyadic [subst_symmetricForms,subst_hitAt]

theorem seed (B : Data) (b q R w y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] hitAt B q R w y) :
    Γ ⊢[PRAAx] (system B).seed (reduce q (inst1 B.D y) R w) (atChannel b q y) := by
  refine .andI ?_ ((argument_at B b q y _).eqTrans
    ((at_shell B.T B.V q _ _ R b w y hq).eqSymm.eqTrans
      (silent_sum _ _ _ _ hq (silent _ _ _ _ _ _ _ _ hq h))))
  change Γ ⊢[PRAAx] lt _ (pw (inst1 (system B).q (atChannel b q y))
    (inst1 (lift B.D) (atChannel b q y)))
  ipra_rw [modulus,lifted]
  exact reduce_lt _ _ _ _ hq

theorem of_affordable (B : Data) (b q y : PTm n)
    (u : Γ ⊢[PRAAx] (system B).affordable (lift B.K) B.E (atChannel b q y)) :
    Γ ⊢[PRAAx] le (pw q (inst1 B.F y+num 3)*inst2 (model B).debit b (pairT q y)) (denominator B y) := by
  rw [Model.debit_at]
  change Γ ⊢[PRAAx] le (pw (inst1 (system B).q (atChannel b q y))
    (inst1 (lift B.F) (atChannel b q y)+num 3)*
      loss (model B).Z (inst1 (model B).volume (atChannel b q y)) (atChannel b q y))
    (common (inst1 (lift B.K) (atChannel b q y)) (inst1 (lift B.F) (atChannel b q y))
      (num 11) (inst1 (lift B.D) (atChannel b q y))) at u
  ipra_rw [modulus,lifted B.K,lifted B.F,lifted B.D] at u using [subst_common,subst_loss]
  exact u

theorem at_two (B : Data) (b R w y : PTm n)
    (cut : Γ ⊢[PRAAx] le two (succ (inst1 B.K y))) (h : Γ ⊢[PRAAx] dyadic B R w y) :
    Γ ⊢[PRAAx] le (pw two (inst1 B.F y+num 3)*inst2 (model B).debit b (pairT two y))
      (denominator B y) := by
  have m := modulus (Γ := Γ) B b two y
  have c := le_congr m.eqSymm (congrSucc (lifted B.K b two y).eqSymm) cut
  have t : Γ ⊢[PRAAx] inst1 (system B).z (atChannel b two y) ≐ y := by
    simp only [system,inst1,atChannel,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
    ipra_rw* [snd_pair]
  refine of_affordable _ _ _ _ ((system B).affordable_flat _ _ _ _
    (le_congr (.eqRefl _) m.eqSymm (le_refl _)) c (Rank.flat_at_two _ _ m ?_)
    (seed B b _ R w y (le_refl _) h.andE₂))
  change Γ ⊢[PRAAx] symmetricForms B.T (inst1 (lift B.D) (atChannel b two y))
    (inst1 (lift B.F) (atChannel b two y)) (inst1 (system B).z (atChannel b two y))
  ipra_rw [t,lifted,lifted] using [subst_symmetricForms]
  exact h.andE₁

#print axioms seed

#print axioms at_two

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

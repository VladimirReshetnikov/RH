import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussMasked

/-! A family on all frequencies below q^f. Its inputs are the integral
equation and target programs, the scalar size programs, and the
selector for retained frequencies. The common denominator depends
only on the conductor limit and the two dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Data where
  T : PTm 2
  V : PTm 2
  K : PTm 1
  F : PTm 1
  D : PTm 1
  E : PTm 1

def lift (H : PTm 1) : PTm 1 := inst1 H (sndT (sndT (var 0)))

def atChannel (b q y : PTm n) := pairT b (pairT q y)
ipra_subst atChannel

theorem lifted (H : PTm 1) (b q y : PTm n) :
    Γ ⊢[PRAAx] inst1 (lift H) (atChannel b q y) ≐ inst1 H y := by
  change Γ ⊢[PRAAx] Syn.subst ![atChannel b q y] (lift H) ≐ _
  simp only [lift,atChannel,subst_inst1,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [snd_pair]

def system (B : Data) : System :=
  ⟨B.T,B.V,fstT (sndT (var 0)),lift B.D,lift B.F,fstT (var 0),sndT (sndT (var 0))⟩

def model (B : Data) : Model := (system B).chosen (lift B.K) B.E

def denominator (B : Data) (y : PTm n) := common (inst1 B.K y) (inst1 B.F y) (num 11) (inst1 B.D y)
ipra_subst denominator [subst_common]

theorem modulus (B : Data) (b q y : PTm n) :
    Γ ⊢[PRAAx] inst1 (system B).q (atChannel b q y) ≐ q := by
  simp only [system,inst1,atChannel,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw* [snd_pair,fst_pair]

theorem single (B : Data) (U : PTm 2) (r : PTm 1) (b q y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (cut : Γ ⊢[PRAAx] le q (succ (inst1 B.K y)))
    (h : Γ ⊢[PRAAx] (system B).rank B.E U r (atChannel b q y)) :
    Γ ⊢[PRAAx] (model B).tests (pw q (inst1 B.F y+num 3)) (denominator B y) (atChannel b q y) := by
  have m := modulus (Γ := Γ) B b q y
  have c := le_congr m.eqSymm (congrSucc (lifted B.K b q y).eqSymm) cut
  have t := (system B).chosen_test (lift B.K) B.E U r _ (le_congr (.eqRefl _) m.eqSymm hq) c h
  change Γ ⊢[PRAAx] (model B).tests (pw (inst1 (system B).q (atChannel b q y))
      (inst1 (lift B.F) (atChannel b q y)+num 3))
    (common (inst1 (lift B.K) (atChannel b q y)) (inst1 (lift B.F) (atChannel b q y))
      (num 11) (inst1 (lift B.D) (atChannel b q y))) (atChannel b q y) at t
  ipra_rw [m,lifted B.K,lifted B.F,lifted B.D] at t using [Model.subst_tests,subst_common]
  exact t

#print axioms single

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

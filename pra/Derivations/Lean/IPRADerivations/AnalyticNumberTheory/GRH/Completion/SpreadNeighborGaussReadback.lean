import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussDensity

/-! Read the actual sample at a centered point of the shell. Its
phase is the digit-weighted sum of the very same equation residues
used in the simultaneous detector, with their original signs. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadNeighborTable (realIndex realBody bias real_at bias_at subst_realIndex)
open SpreadNeighborBox (frequencies)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitAt (B : Data) (q y : PTm n) :=
  pointScale (inst1 B.K y) (inst1 B.F y) (num 11) (inst1 B.D y) q

def panelScale (B : Data) := (system B).chosenScale (lift B.K) B.E

theorem active_scale (B : Data) (b q y : PTm n)
    (hit : Γ ⊢[PRAAx] inst1 B.E (atChannel b q y) ≐ one) :
    Γ ⊢[PRAAx] inst1 (panelScale B) (atChannel b q y) ≐ unitAt B q y := by
  rw [panelScale,System.chosen_at]
  refine ((congrMul (eqb_of_eq hit) (.eqRefl _)).eqTrans (one_mul _)).eqTrans ?_
  change Γ ⊢[PRAAx] pointScale (inst1 (lift B.K) (atChannel b q y))
    (inst1 (lift B.F) (atChannel b q y)) (num 11) (inst1 (lift B.D) (atChannel b q y))
    (inst1 (system B).q (atChannel b q y)) ≐ _
  ipra_rw [modulus,lifted,lifted,lifted] using [subst_pointScale]

theorem argument_at (B : Data) (b q y u : PTm n) :
    Γ ⊢[PRAAx] (system B).argument u (atChannel b q y) ≐
      rem (phase B.T B.V q (inst1 B.D y) (inst1 B.F y) b u y) q := by
  have h : Γ ⊢[PRAAx] inst1 (system B).r (atChannel b q y) ≐ b := by
    simp only [system,inst1,atChannel,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
    exact fst_pair _ _
  have t : Γ ⊢[PRAAx] inst1 (system B).z (atChannel b q y) ≐ y := by
    simp only [system,inst1,atChannel,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
    ipra_rw* [snd_pair]
  unfold System.argument
  ipra_rw [h,t,modulus] using [subst_phase]
  change Γ ⊢[PRAAx] rem (phase B.T B.V q (inst1 (lift B.D) (atChannel b q y))
    (inst1 (lift B.F) (atChannel b q y)) b u y) q ≐ _
  ipra_rw* [lifted] using [subst_phase]

theorem at_detector (B : Data) (b q y R w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hit : Γ ⊢[PRAAx] inst1 B.E (atChannel b q y) ≐ one) :
    let x := atChannel b q y
    let d := inst1 B.D y
    let f := inst1 B.F y
    let u := reduce q d R w
    let t := rem (combine q b f (frequencies B.T B.V f d R q w y)) q
    Γ ⊢[PRAAx] (inst2 (model B).Z.P u x ≐ realIndex q (unitAt B q y) t) ⋏
      (inst2 (model B).Z.M u x ≐ two*unitAt B q y) := by
  intro x d f u t
  have h := active_scale B b q y hit
  have a := (argument_at (Γ := Γ) B b q y u).eqTrans
    (at_shell B.T B.V q d f R b w y hq).eqSymm
  change Γ ⊢[PRAAx] (inst2 ((system B).read (realBody (system B).q (panelScale B))) u x ≐ _) ⋏
    (inst2 ((system B).read (bias (panelScale B))) u x ≐ _)
  rw [System.read_at,System.read_at,real_at,bias_at]
  refine .andI ?_ (congrMul (.eqRefl _) h)
  ipra_congr (realIndex (var 0) (var 1) (var 2) : PTm 3) with [modulus B b q y,h,a]

#print axioms at_detector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

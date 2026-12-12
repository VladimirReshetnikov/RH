import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussStackRank

/-! Test the same integral completion at each conductor. In
particular, it need not be the matrix of that frequency. A single
invertible digit and the determinant condition suffice even if
the frequency combination itself has zero determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open SpreadNeighborDiscriminantDual (coprime subst_coprime)
open Rank (width subst_width)
open Rank.Cofactor (disc subst_disc responses subst_responses span)
open Rank.Cofactor.Stack (stack subst_stack ready subst_ready prepared subst_prepared)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def probeWidth (B : Data) (y : PTm n) := two*width (inst1 B.F y)

def commonMatrix (B : Data) (C : PTm 3) (y : PTm n) :=
  stack B.T C (inst1 B.D y) (probeWidth B y) (inst1 B.F y) y

def tests (B : Data) (C : PTm 3) (q b t y : PTm n) :=
  lt t (inst1 B.F y) ⋏ coprime (digit q b t) q ⋏
    coprime (disc (commonMatrix B C y) (inst1 B.D y) q) q

def stackRow (B : Data) (C : PTm 3) (U : PTm 1) (q y : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (inst1 B.F (Syn.shift y))) ⟶
    (inst1 B.E (atChannel (var 0) (Syn.shift q) (Syn.shift y)) ≐ one) ⟶
      tests B C (Syn.shift q) (var 0) (inst1 U (atChannel (var 0) (Syn.shift q) (Syn.shift y))) (Syn.shift y))

def stacked (B : Data) (C : PTm 3) (U : PTm 1) (y : PTm n) :=
  Fm.all (lt (var 0) (inst1 B.K (Syn.shift y)) ⟶ lt two (var 0+two) ⟶
    stackRow B C U (var 0+two) (Syn.shift y))

def stackProbes (B : Data) (C : PTm 3) (U : PTm 1) :=
  Rank.Cofactor.Stack.probes (system B) C (span (system B)) U

ipra_subst probeWidth [subst_width]
ipra_subst commonMatrix [subst_stack,subst_probeWidth]
ipra_subst tests [subst_coprime,subst_digit,subst_disc,subst_commonMatrix]
ipra_subst stackRow [subst_tests,subst_atChannel,Syn.subst_shift,Syn.shift_subst]
ipra_subst stacked [subst_stackRow,Syn.subst_shift,Syn.shift_subst]

theorem prepare (B : Data) (C : PTm 3) (q b t y : PTm n)
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (integers : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral (commonMatrix B C y) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] tests B C q b t y) :
    Γ ⊢[PRAAx] prepared (system B) C (inst1 (span (system B)) (atChannel b q y)) t (atChannel b q y) := by
  have r : Γ ⊢[PRAAx] inst1 (system B).r (atChannel b q y) ≐ b := by
    simp only [system,inst1,atChannel,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
    exact fst_pair _ _
  have z : Γ ⊢[PRAAx] inst1 (system B).z (atChannel b q y) ≐ y := by
    simp only [system,inst1,atChannel,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
    ipra_rw* [snd_pair]
  change Γ ⊢[PRAAx] ready B.T C (inst1 (system B).q (atChannel b q y)) (inst1 (lift B.D) (atChannel b q y))
    (inst1 (span (system B)) (atChannel b q y)) (inst1 (lift B.F) (atChannel b q y))
    (inst1 (system B).z (atChannel b q y)) (inst1 (system B).r (atChannel b q y)) t
  ipra_rw [modulus,lifted,first_columns,lifted,z,r] using [subst_ready]
  exact .andI h.andE₁ (.andI h.andE₂.andE₁ (.andI room (.andI integers h.andE₂.andE₂)))

theorem row_of_stack (B : Data) (C : PTm 3) (U : PTm 1) (q y : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q)
    (room : Γ ⊢[PRAAx] le (inst1 B.F y*probeWidth B y) (inst1 B.D y))
    (integers : Γ ⊢[PRAAx] SpreadNeighborIntegral.integral (commonMatrix B C y) (inst1 B.D y))
    (h : Γ ⊢[PRAAx] stackRow B C U q y) :
    Γ ⊢[PRAAx] eligible B (stackProbes B C U) q y := by
  unfold eligible
  ipra_enter [hb,hit] with [hq,room,integers] using [subst_inst1,subst_width,subst_probeWidth,subst_commonMatrix,
    SpreadNeighborIntegral.subst_integral,subst_atChannel,subst_responses]
  have g := prepare B C _ _ _ _ room integers ((h.allOpen.wk2.impE hb).impE hit)
  have p := le_congr (.eqRefl _) (modulus B (var 0) (Syn.shift q) (Syn.shift y)).eqSymm (le_of_lt hq)
  have t := Rank.Cofactor.Stack.implemented (system B) C (span (system B)) U _ p g
  ipra_rw [first_columns] at t using [subst_responses]
  exact t

#print axioms row_of_stack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

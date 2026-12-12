import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussScreen

/-! Filter a proposed list of primitive frequencies by the computed
polar test. The global comparison is required for exactly this
filtered list. No claim is made here that discarded frequencies
are negligible. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

open_ipra
open LeanProofs.IPRA.Analysis
open Rank (failures subst_failures width candidate)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborShellSampling (density)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def screened (B : Data) : Data :=
  {B with E := eqb (failures (system B) (var 0) + monus one (eqb B.E one)) zero}

theorem screen_at (B : Data) (x : PTm n) :
    inst1 (screened B).E x =
      eqb (failures (system B) x+monus one (eqb (inst1 B.E x) one)) zero := by
  simp only [screened,inst1,subst_eqb,subst_failures,PTm.subst_add,PTm.subst_monus,one,
    PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero]

theorem retained (B : Data) (x : PTm n) (h : Γ ⊢[PRAAx] inst1 (screened B).E x ≐ one) :
    Γ ⊢[PRAAx] (inst1 B.E x ≐ one) ⋏ Rank.block (system B) (candidate (system B)) x := by
  rw [screen_at] at h
  have t := Common.eq_of_eqb h
  exact .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_right t))
    (Rank.screen _ _ (Common.add_eq_zero_left t))

theorem preserve (B : Data) (V : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] inst1 B.E x ≐ one)
    (u : Γ ⊢[PRAAx] Rank.block (system B) V x) :
    Γ ⊢[PRAAx] inst1 (screened B).E x ≐ one := by
  rw [screen_at]
  exact eqb_of_eq ((congrAdd (Rank.accepted _ _ _ u)
    ((congrMonus (.eqRefl _) (eqb_of_eq h)).eqTrans (monus_self _))).eqTrans (zero_add _))

theorem screened_blocks (B : Data) (y : PTm n) :
    Γ ⊢[PRAAx] blocks (screened B) (candidate (system B)) y := by
  unfold blocks
  ipra_enter [_hi] using [subst_blockAt,subst_inst1]
  unfold blockAt
  ipra_enter [_hb,e] using [Rank.subst_block,subst_inst1,subst_atChannel]
  exact (retained _ _ e).andE₂

theorem density_of_screen (B : Data) (A : Program)
    (Q : PTm 2) (p i x D a y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (dim : Γ ⊢[PRAAx] le (width (inst1 B.F y)) (inst1 B.D y))
    (comparison : Γ ⊢[PRAAx] let f := inst1 B.F y
      let J := mainTerm A p i f x D a
      let H := denominator B y
      let debit := (model (screened B)).debit
      le (two*(J*H)) (two*(weighted A Q i x*H)+two*(J*total debit f (inst1 B.K y) y)+J*H)) :
    Γ ⊢[PRAAx] density A Q p i (inst1 B.F y) x D a :=
  density_of_blocks (screened B) _ A Q _ _ _ _ _ _ hd dim (screened_blocks B y) comparison

#print axioms preserve

#print axioms density_of_screen

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Family

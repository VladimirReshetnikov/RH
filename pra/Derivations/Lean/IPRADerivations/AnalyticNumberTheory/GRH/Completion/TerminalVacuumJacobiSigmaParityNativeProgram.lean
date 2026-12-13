import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityCosts

/-! Finite matrix programs for the named parity contributions and their observation costs. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNativeProgram

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalVacuumJacobiSigmaParityProgram (parameters)
open TerminalVacuumJacobiSigmaParityCommon (original errorCost)
open TerminalVacuumJacobiSigmaParityCosts (subst_original subst_errorCost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def payload (N d L : PTm n) (a b r s : ZT n) :=
  parameters zero zero N d zero L zero a b r s
ipra_subst payload [TerminalVacuumJacobiSigmaParityProgram.subst_parameters]

def eval (op : Bool) (N d L i j : PTm n) (a b r s : ZT n) : PTm n :=
  if op then errorCost N d a b r s ⟨i,L⟩ ⟨j,L⟩ else original N d a b r s ⟨i,L⟩ ⟨j,L⟩

@[simp] theorem subst_eval {m : ℕ} (σ : Fin n → PTm m) (op : Bool)
    (N d L i j : PTm n) (a b r s : ZT n) :
    Syn.subst σ (eval op N d L i j a b r s) =
      eval op (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ L) (Syn.subst σ i) (Syn.subst σ j)
        (a.subst σ) (b.subst σ) (r.subst σ) (s.subst σ) := by
  cases op <;> simp only [eval,Bool.false_eq_true,if_false,if_true,subst_original,subst_errorCost] <;> rfl

private def raw (op : Bool) (N d L i j ap an bp bn rp rn sp sn : PTm n) :=
  eval op N d L i j ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨sp,sn⟩

private theorem subst_raw {m : ℕ} (σ : Fin n → PTm m) (op : Bool)
    (N d L i j ap an bp bn rp rn sp sn : PTm n) :
    Syn.subst σ (raw op N d L i j ap an bp bn rp rn sp sn) =
      raw op (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ L) (Syn.subst σ i) (Syn.subst σ j)
        (Syn.subst σ ap) (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn)
        (Syn.subst σ rp) (Syn.subst σ rn) (Syn.subst σ sp) (Syn.subst σ sn) := by
  simp only [raw,subst_eval]
  rfl

def plane (op : Bool) : PTm 3 :=
  let x := sndT (var 2)
  let nc := fstT (sndT (fstT x))
  let el := sndT (sndT (fstT x))
  let a := fstT (fstT (sndT x))
  let b := sndT (fstT (sndT x))
  let r := fstT (sndT (sndT x))
  let s := sndT (sndT (sndT x))
  raw op (fstT nc) (sndT nc) (sndT el)
    (var 0) (var 1) (fstT a) (sndT a) (fstT b) (sndT b) (fstT r) (sndT r) (fstT s) (sndT s)

theorem plane_at (op : Bool) (N d L i j : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst3 (plane op) i j (payload N d L a b r s) ≐
      eval op N d L i j a b r s := by
  change Γ ⊢[PRAAx] inst3 (plane op) i j (payload N d L a b r s) ≐
    raw op N d L i j a.pos a.neg b.pos b.neg r.pos r.neg s.pos s.neg
  simp only [inst3,plane,subst_raw,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (raw op (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13)
    with [(by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      .eqRefl i,
      .eqRefl j,
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [payload,parameters,TerminalVacuumJacobiSigmaParityCut.args])]
    using [subst_raw]

#print axioms plane_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityNativeProgram

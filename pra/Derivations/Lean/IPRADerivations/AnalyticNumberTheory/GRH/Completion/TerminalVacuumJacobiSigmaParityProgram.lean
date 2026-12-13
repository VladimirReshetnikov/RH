import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityRoute

/-! Literal matrix programs for the two arrays and their index maps, with shared parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 385000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityProgram

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalVacuumJacobiSigmaParityInterleave (tag subst_tag bit_bound interleave inst_congr)
open TerminalVacuumJacobiSigmaParityInverse (bit)
open TerminalVacuumJacobiSigmaParityRank (count subst_count)
open TerminalVacuumJacobiSigmaParityCut (args subst_args)
open TerminalVacuumJacobiSigmaParityRoute (send receive subst_send subst_receive subst_rowIndex subst_colIndex)
open TerminalVacuumJacobiSigmaParityCell (value)
open TerminalVacuumJacobiSigmaParityBoundary (clippedCell subst_clippedCell)
open TerminalVacuumJacobiSigmaParityOrdinal (source target lengthIn lengthOut source_bound target_bound
  subst_source subst_target subst_lengthIn subst_lengthOut)

variable {n : ℕ} {Γ : List (Fm PTm n)}

inductive Op where
  | sample (left right : Bool)
  | index (left right : Bool)
  | product (odd : Bool)
  | inverse (odd : Bool)

def parameters (p q N c e L H : PTm n) (a b r s : ZT n) :=
  pairT (pairT H (count L)) (args p q N c e L a b r s)
ipra_subst parameters [subst_count,TerminalVacuumJacobiSigmaParityCut.subst_args]

def eval (op : Op) (p q N c e L H i j : PTm n) (a b r s : ZT n) : PTm n :=
  match op with
  | .sample x y => clippedCell x y p q N c e L i j a b r s
  | .index x y => send x y N L i j b s
  | .product o => value o p q N c e L i j a b r s
  | .inverse o => receive o N L H i j b s

ipra_subst value [TerminalVacuumJacobiSummand.subst_sample,subst_rowIndex,subst_colIndex]

@[simp] theorem subst_eval {m : ℕ} (σ : Fin n → PTm m) (op : Op)
    (p q N c e L H i j : PTm n) (a b r s : ZT n) :
    Syn.subst σ (eval op p q N c e L H i j a b r s) =
      eval op (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ e)
        (Syn.subst σ L) (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j)
        (a.subst σ) (b.subst σ) (r.subst σ) (s.subst σ) := by
  cases op <;> simp only [eval,subst_clippedCell,subst_send,subst_value,subst_receive]

private def raw (op : Op) (p q N c e L H i j ap an bp bn rp rn sp sn : PTm n) :=
  eval op p q N c e L H i j ⟨ap,an⟩ ⟨bp,bn⟩ ⟨rp,rn⟩ ⟨sp,sn⟩

private theorem subst_raw {m : ℕ} (σ : Fin n → PTm m) (op : Op)
    (p q N c e L H i j ap an bp bn rp rn sp sn : PTm n) :
    Syn.subst σ (raw op p q N c e L H i j ap an bp bn rp rn sp sn) =
      raw op (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ e)
        (Syn.subst σ L) (Syn.subst σ H) (Syn.subst σ i) (Syn.subst σ j)
        (Syn.subst σ ap) (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn)
        (Syn.subst σ rp) (Syn.subst σ rn) (Syn.subst σ sp) (Syn.subst σ sn) := by
  simp only [raw,subst_eval]
  rfl

def plane (op : Op) : PTm 3 :=
  let x := sndT (var 2)
  let pq := fstT (fstT x)
  let nc := fstT (sndT (fstT x))
  let el := sndT (sndT (fstT x))
  let a := fstT (fstT (sndT x))
  let b := sndT (fstT (sndT x))
  let r := fstT (sndT (sndT x))
  let s := sndT (sndT (sndT x))
  raw op (fstT pq) (sndT pq) (fstT nc) (sndT nc) (fstT el) (sndT el) (fstT (fstT (var 2)))
    (var 0) (var 1) (fstT a) (sndT a) (fstT b) (sndT b) (fstT r) (sndT r) (fstT s) (sndT s)

theorem plane_at (op : Op) (p q N c e L H i j : PTm n) (a b r s : ZT n) :
    Γ ⊢[PRAAx] inst3 (plane op) i j (parameters p q N c e L H a b r s) ≐
      eval op p q N c e L H i j a b r s := by
  change Γ ⊢[PRAAx] inst3 (plane op) i j (parameters p q N c e L H a b r s) ≐
    raw op p q N c e L H i j a.pos a.neg b.pos b.neg r.pos r.neg s.pos s.neg
  simp only [inst3,plane,subst_raw,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_congr (raw op (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
    (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) (var 15) (var 16) : PTm 17)
    with [(by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      .eqRefl i,
      .eqRefl j,
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args]),
      (by ipra_pair_simp using [parameters,TerminalVacuumJacobiSigmaParityCut.args])]
    using [subst_raw]

#print axioms plane_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityProgram

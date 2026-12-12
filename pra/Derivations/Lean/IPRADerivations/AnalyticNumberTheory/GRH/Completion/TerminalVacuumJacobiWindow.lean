import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiIndex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! A primitive recursive finite Jacobi section sums both signed
indices about the Euclidean center. Its torsion periodicity is an
exact equality at every cutoff and both finite observation clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum)
open TerminalVacuumJacobiIndex (paired subst_paired paired_shift)
open TerminalVacuumJacobiSummand (numeratorShift subst_numeratorShift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p q N c d : PTm n) (a b : ZT n) :=
  pairT (pairT p q) (pairT (pairT N (pairT c d)) (pairT (pairT a.pos a.neg) (pairT b.pos b.neg)))

ipra_subst data [ZT.subst]

private def row (p q N c d ap an bp bn j : PTm n) :=
  paired p q N c d ⟨ap,an⟩ ⟨bp,bn⟩ j

private theorem subst_row {m : ℕ} (σ : Fin n → PTm m) (p q N c d ap an bp bn j : PTm n) :
    Syn.subst σ (row p q N c d ap an bp bn j) =
      row (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ d)
        (Syn.subst σ ap) (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn) (Syn.subst σ j) := by
  simp only [row,subst_paired,ZT.subst]

def body : PTm 2 :=
  let x := var 1
  let pq := fstT x
  let guard := fstT (sndT x)
  let values := sndT (sndT x)
  let a := fstT values
  let b := sndT values
  row (fstT pq) (sndT pq) (fstT guard) (fstT (sndT guard)) (sndT (sndT guard))
    (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def window (p q N c d K : PTm n) (a b : ZT n) := sum body K (data p q N c d a b)

theorem body_at (p q N c d j : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] inst2 body j (data p q N c d a b) ≐ paired p q N c d a b j := by
  let x := data p q N c d a b
  let pq := fstT x
  let guard := fstT (sndT x)
  let values := sndT (sndT x)
  let u := fstT values
  let v := sndT values
  have rp : Γ ⊢[PRAAx] fstT pq ≐ p := by ipra_pair_simp using [pq,x,data]
  have rq : Γ ⊢[PRAAx] sndT pq ≐ q := by ipra_pair_simp using [pq,x,data]
  have rN : Γ ⊢[PRAAx] fstT guard ≐ N := by ipra_pair_simp using [guard,x,data]
  have rc : Γ ⊢[PRAAx] fstT (sndT guard) ≐ c := by ipra_pair_simp using [guard,x,data]
  have rd : Γ ⊢[PRAAx] sndT (sndT guard) ≐ d := by ipra_pair_simp using [guard,x,data]
  have rup : Γ ⊢[PRAAx] fstT u ≐ a.pos := by ipra_pair_simp using [u,values,x,data]
  have run : Γ ⊢[PRAAx] sndT u ≐ a.neg := by ipra_pair_simp using [u,values,x,data]
  have rvp : Γ ⊢[PRAAx] fstT v ≐ b.pos := by ipra_pair_simp using [v,values,x,data]
  have rvn : Γ ⊢[PRAAx] sndT v ≐ b.neg := by ipra_pair_simp using [v,values,x,data]
  have read : Γ ⊢[PRAAx] row (fstT pq) (sndT pq) (fstT guard) (fstT (sndT guard)) (sndT (sndT guard))
      (fstT u) (sndT u) (fstT v) (sndT v) j ≐ row p q N c d a.pos a.neg b.pos b.neg j := by
    ipra_congr (row (var 0) (var 1) (var 2) (var 3) (var 4)
      (var 5) (var 6) (var 7) (var 8) (var 9) : PTm 10)
      with [rp,rq,rN,rc,rd,rup,run,rvp,rvn,.eqRefl j] using [subst_row]
  change Γ ⊢[PRAAx] inst2 body j (data p q N c d a b) ≐ row p q N c d a.pos a.neg b.pos b.neg j
  simpa only [body,inst2,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,pq,guard,u,v,values,x] using read

/-- The complete finite sum of the two signed Jacobi halves is
invariant under the actual torsion period displacement. -/
theorem window_shift (p q N c d K : PTm n) (a b u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] window p q N c d K (numeratorShift N a u) (numeratorShift N b v) ≐
      window p q N c d K a b := by
  unfold window
  ipra_qsum_congr [_hi] with [hN] using [subst_data,subst_numeratorShift]
  ipra_scope j sh Δ
  let w := fun (r : ZT n) => r.subst (fun i => var i.succ)
  exact (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j _ _).eqTrans
    ((paired_shift (sh p) (sh q) (sh N) (sh c) (sh d) (w a) (w b) (w u) (w v) j hN).eqTrans
      (body_at (sh p) (sh q) (sh N) (sh c) (sh d) j _ _).eqSymm)

#print axioms body_at
#print axioms window_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiWindow

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeWindow

/-! Evaluate the native holomorphic sample at one point while keeping
the index addresses of a chosen center. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiAddressedWindow

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum addBody inst2_addBody sum_add sum_congr_bounded termsEqual)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open TerminalVacuumJacobiGaugeSamples (holomorphicSample subst_holomorphicSample)
open TerminalVacuumJacobiGaugeWindow
  (holomorphicBody holomorphicData holomorphicWindow subst_holomorphicData holomorphic_body_at)
open TerminalVacuumJacobiIndex (mode subst_mode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p q N c e H : PTm n) (a b O : ZT n) :=
  pairT (pairT O.pos O.neg) (holomorphicData p q N c e H a b)

ipra_subst data

private def entry (back : Bool) (p q N c e H ap an bp bn op on j : PTm n) :=
  holomorphicSample p q N c e H ⟨ap,an⟩ ⟨bp,bn⟩ (mode back N ⟨op,on⟩ j)

private theorem subst_entry {m : ℕ} (σ : Fin n → PTm m) (back : Bool)
    (p q N c e H ap an bp bn op on j : PTm n) :
    Syn.subst σ (entry back p q N c e H ap an bp bn op on j) =
      entry back (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c)
        (Syn.subst σ e) (Syn.subst σ H) (Syn.subst σ ap) (Syn.subst σ an)
        (Syn.subst σ bp) (Syn.subst σ bn) (Syn.subst σ op) (Syn.subst σ on) (Syn.subst σ j) := by
  simp only [entry,subst_holomorphicSample,subst_mode]
  rfl

def arm (back : Bool) : PTm 2 :=
  let w := sndT (var 1)
  let s := sndT w
  let pq := fstT s
  let nc := fstT (sndT s)
  let a := fstT (sndT (sndT s))
  let b := sndT (sndT (sndT s))
  let o := fstT (var 1)
  entry back (fstT pq) (sndT pq) (fstT nc) (fstT (sndT nc)) (sndT (sndT nc)) (fstT w)
    (fstT a) (sndT a) (fstT b) (sndT b) (fstT o) (sndT o) (var 0)

def body : PTm 2 := GaussianRationalFiniteSum.addBody (arm false) (arm true)

def window (p q N c e H K : PTm n) (a b O : ZT n) := sum body K (data p q N c e H a b O)

theorem arm_at (back : Bool) (p q N c e H j : PTm n) (a b O : ZT n) :
    Γ ⊢[PRAAx] inst2 (arm back) j (data p q N c e H a b O) ≐
      holomorphicSample p q N c e H a b (mode back N O j) := by
  let x := data p q N c e H a b O
  let w := sndT x
  let s := sndT w
  let pq := fstT s
  let nc := fstT (sndT s)
  let a₀ := fstT (sndT (sndT s))
  let b₀ := sndT (sndT (sndT s))
  let o := fstT x
  have read : Γ ⊢[PRAAx] entry back (fstT pq) (sndT pq) (fstT nc) (fstT (sndT nc)) (sndT (sndT nc)) (fstT w)
      (fstT a₀) (sndT a₀) (fstT b₀) (sndT b₀) (fstT o) (sndT o) j ≐
        entry back p q N c e H a.pos a.neg b.pos b.neg O.pos O.neg j := by
    ipra_congr (entry back (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
      (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) : PTm 13)
      with [(by ipra_pair_simp using [pq,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [pq,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [w,x,data,holomorphicData]),
        (by ipra_pair_simp using [a₀,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [a₀,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [b₀,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [b₀,s,w,x,data,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [o,x,data]),(by ipra_pair_simp using [o,x,data]),.eqRefl j]
      using [subst_entry]
  change Γ ⊢[PRAAx] inst2 (arm back) j x ≐ entry back p q N c e H a.pos a.neg b.pos b.neg O.pos O.neg j
  simpa only [arm,inst2,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,pq,nc,a₀,b₀,o,w,s] using read

theorem body_at (p q N c e H j : PTm n) (a b O : ZT n) :
    Γ ⊢[PRAAx] inst2 body j (data p q N c e H a b O) ≐
      qadd (holomorphicSample p q N c e H a b (mode false N O j))
        (holomorphicSample p q N c e H a b (mode true N O j)) := by
  rw [body,GaussianRationalFiniteSum.inst2_addBody]
  exact qadd_congr (arm_at false p q N c e H j a b O) (arm_at true p q N c e H j a b O)

theorem split (p q N c e H K : PTm n) (a b O : ZT n) :
    Γ ⊢[PRAAx] window p q N c e H K a b O ≐
      qadd (sum (arm false) K (data p q N c e H a b O)) (sum (arm true) K (data p q N c e H a b O)) :=
  GaussianRationalFiniteSum.sum_add (arm false) (arm true) K (data p q N c e H a b O)

theorem own (p q N c e H K : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] window p q N c e H K a b b ≐ holomorphicWindow p q N c e H K a b := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hj] using [subst_data,subst_holomorphicData]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  exact (body_at (Γ := Δ) (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b) (w b)).eqTrans
    (holomorphic_body_at (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b)).eqSymm

#print axioms arm_at
#print axioms own

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiAddressedWindow

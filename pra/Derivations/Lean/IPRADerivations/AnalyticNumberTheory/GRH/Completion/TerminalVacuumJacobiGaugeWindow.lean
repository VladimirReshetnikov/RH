import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindow

/-! The checked gauge comparison sums over the exact paired indices in
the original finite Jacobi evaluator. One explicit dyadic radius pays
both rows of every occupied frequency pair. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeWindow

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul subst_qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open QSumTactics (qsum_distance_add_same)
open TerminalVacuumJacobiGaugeSamples (gauge holomorphicSample subst_gauge subst_holomorphicSample sample_comparison)
open TerminalVacuumJacobiIndex (mode subst_mode)
open TerminalVacuumJacobiWindow (window subst_data body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowBudget : PTm n := TerminalVacuumJacobiGaugeSamples.budget+TerminalVacuumJacobiGaugeSamples.budget
ipra_subst rowBudget [TerminalVacuumJacobiGaugeSamples.subst_budget]

def holomorphicData (p q N c e H : PTm n) (a b : ZT n) :=
  pairT H (TerminalVacuumJacobiWindow.data p q N c e a b)

ipra_subst holomorphicData [subst_data]

private def row (p q N c e H ap an bp bn j : PTm n) :=
  let a : ZT n := ⟨ap,an⟩
  let b : ZT n := ⟨bp,bn⟩
  qadd (holomorphicSample p q N c e H a b (mode false N b j))
    (holomorphicSample p q N c e H a b (mode true N b j))

private theorem subst_row {m : ℕ} (σ : Fin n → PTm m) (p q N c e H ap an bp bn j : PTm n) :
    Syn.subst σ (row p q N c e H ap an bp bn j) =
      row (Syn.subst σ p) (Syn.subst σ q) (Syn.subst σ N) (Syn.subst σ c) (Syn.subst σ e)
        (Syn.subst σ H) (Syn.subst σ ap) (Syn.subst σ an) (Syn.subst σ bp) (Syn.subst σ bn) (Syn.subst σ j) := by
  simp only [row,subst_qadd,subst_holomorphicSample,subst_mode]
  rfl

def holomorphicBody : PTm 2 :=
  let x := sndT (var 1)
  let pq := fstT x
  let nc := fstT (sndT x)
  let a := fstT (sndT (sndT x))
  let b := sndT (sndT (sndT x))
  row (fstT pq) (sndT pq) (fstT nc) (fstT (sndT nc)) (sndT (sndT nc)) (fstT (var 1))
    (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def holomorphicWindow (p q N c e H K : PTm n) (a b : ZT n) :=
  sum holomorphicBody K (holomorphicData p q N c e H a b)

theorem holomorphic_body_at (p q N c e H j : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] inst2 holomorphicBody j (holomorphicData p q N c e H a b) ≐
      qadd (holomorphicSample p q N c e H a b (mode false N b j))
        (holomorphicSample p q N c e H a b (mode true N b j)) := by
  let w := holomorphicData p q N c e H a b
  let x := sndT w
  let pq := fstT x
  let nc := fstT (sndT x)
  let u := fstT (sndT (sndT x))
  let v := sndT (sndT (sndT x))
  have rH : Γ ⊢[PRAAx] fstT w ≐ H := fst_pair _ _
  have read : Γ ⊢[PRAAx] row (fstT pq) (sndT pq) (fstT nc) (fstT (sndT nc)) (sndT (sndT nc)) (fstT w)
      (fstT u) (sndT u) (fstT v) (sndT v) j ≐ row p q N c e H a.pos a.neg b.pos b.neg j := by
    ipra_congr (row (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
      with [(by ipra_pair_simp using [pq,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [pq,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [nc,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        rH,
        (by ipra_pair_simp using [u,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [u,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [v,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]),
        (by ipra_pair_simp using [v,x,w,holomorphicData,TerminalVacuumJacobiWindow.data]), .eqRefl j]
      using [subst_row]
  change Γ ⊢[PRAAx] inst2 holomorphicBody j w ≐ row p q N c e H a.pos a.neg b.pos b.neg j
  simpa only [holomorphicBody,inst2,subst_row,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,pq,nc,u,v,x] using read

/-- Multiply the original finite window by the sampled gauge, or
evaluate the damped holomorphic Fourier window directly. The difference
is paid uniformly for both original observation clocks. -/
theorem window_comparison (p q N c e H K t : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (gauge p q N c e H a b) (window p q N c e K a b))
      (holomorphicWindow p q N c e H K a b) (K*rowBudget) (unit t) := by
  have hU := unit_positive (Γ := Γ) t
  refine distance_symmetric _ _ _ _ hU ?_
  ipra_qsum_dist rowBudget (unit t) [_hi] with [hN,he,hp,hq] using
    [window,holomorphicWindow,subst_data,subst_holomorphicData,subst_rowBudget,subst_unit,subst_gauge,subst_phasePrecisionFloor]
  ipra_scope j sh Δ
  let w := fun (z : ZT n) => z.subst (fun i => var i.succ)
  let G := gauge (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (w a) (w b)
  let b₀ := mode false (sh N) (w b) j
  let b₁ := mode true (sh N) (w b) j
  let sample := TerminalVacuumJacobiSummand.sample (sh p) (sh q) (sh N) (sh c) (sh e) (w a) (w b)
  have rowAt (i : ZT (n+1)) :=
    sample_comparison (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) (sh t) (w a) (w b) i hN he hp hq
  have radius := unit_positive (Γ := Δ) (sh t)
  have pair := qsum_distance_add_same radius (rowAt b₀) (rowAt b₁)
  have first := (qmul_add (Γ := Δ) G (sample b₀) (sample b₁)).eqSymm.eqTrans
    (qmul_congr (.eqRefl G) (body_at (sh p) (sh q) (sh N) (sh c) (sh e) j (w a) (w b)).eqSymm)
  have last := (holomorphic_body_at (Γ := Δ) (sh p) (sh q) (sh N) (sh c) (sh e) (sh H) j (w a) (w b)).eqSymm
  exact distance_symmetric _ _ _ _ radius (distance_congr first last (.eqRefl _) (.eqRefl _) pair)

#print axioms holomorphic_body_at
#print axioms window_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiGaugeWindow

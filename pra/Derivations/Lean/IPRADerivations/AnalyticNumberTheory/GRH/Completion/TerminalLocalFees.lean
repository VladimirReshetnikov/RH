import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalProfile

/-! Fix one rational multiplication matrix A, its degree m and
a common scale F before inspecting primes. At each prime the
computed row target is F times the signed gain minus that row's
correction. The basis and action in this basis can vary with p.
Beyond the probe range the denominator of det A suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalFees

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (denominatorOf subst_denominatorOf)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingMean (rows)
open TerminalEmbeddingSource (fees fees_at outside)
open TerminalGainPrice (at_variable)
open TerminalLocalProfile (test corrected)
open TerminalNewtonPrefix (subst_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def targets (a E : ZB) (F : PTm 1) : ZB :=
  let p := fstT (var 1)
  let x := sndT (var 1)
  let d := ZT.ofNat (scalarAt F x)*a.val p x-E.val (var 0) (var 1)
  ⟨d.pos,d.neg⟩

theorem target_at (a E : ZB) (F : PTm 1) (i p x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((targets a E F).val i (pairT p x))
      (ZT.ofNat (scalarAt F x)*a.val p x-E.val i (pairT p x)) := by
  change Γ ⊢[PRAAx] ZT.eq (ZT.subst ![i,pairT p x]
    (ZT.ofNat (scalarAt F (sndT (var 1)))*a.val (fstT (var 1)) (sndT (var 1))-E.val (var 0) (var 1))) _
  simp only [ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_scalarAt,subst_fstT,subst_sndT,subst_val,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair p x,snd_pair p x] using
    [ZT.subst_eq,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,subst_val,subst_scalarAt]
  exact ZT.derive rfl

theorem price (a E : ZB) (F : PTm 1) (p m x : PTm n) :
    Γ ⊢[PRAAx] rows (targets a E F) E one m (pairT p x) (ZT.ofNat (scalarAt F x)*a.val p x) := by
  unfold rows
  ipra_enter [_hi,_hw] using [subst_pairT,ZT.subst_mul,ZT.subst_ofNat,subst_scalarAt,subst_val]
  ipra_scope i sh Δ shifting [p,x]
  change Δ ⊢[PRAAx] zle (ZT.ofNat (scalarAt F x')*a.val p' x')
    ((targets a E F).val i (pairT p' x')+E.val i (pairT p' x'))
  ipra_zle 0 with ZT.toZ_eq (target_at (Γ := Δ) a E F i p' x')

def checks (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    test (targets a E F) (var 0) (scalarAt A z) (scalarAt m z) (scalarAt F z)
      (inst2 B (var 0) z) (inst2 Y (var 0) z) (pairT (var 0) z))

theorem charges (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N C x : PTm n)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (scalarAt A x) (scalarAt m x)))
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (determinant (scalarAt A x) (scalarAt m x))) N)
    (h : Γ ⊢[PRAAx] checks a E A m F B Y N x) :
    Γ ⊢[PRAAx] TerminalCorrectedGain.tests a (fees E one m) (m*F)
      (determinant (scalarAt A x) (scalarAt m x)) (scalarAt (m*F) x) (scalarAt m x) N C x := by
  unfold TerminalCorrectedGain.tests
  ipra_enter [_hi,hp] with [hn,cover] using
    [subst_scalarAt,subst_nonzero,subst_denominatorOf,subst_determinant]
  ipra_scope p sh Δ shifting [N,x]
  ipra_split
  · refine .impI ?_
    have d := (h.allOpen.wk.wk.wk.impE Prf.hyp0).impE hp.wk
    have r := corrected (targets a E F) E p (scalarAt A x') (scalarAt m x') (scalarAt F x')
      (inst2 B p x') (inst2 Y p x') (pairT p x') (a.val p x') hp.wk hn.wk d
      (price a E F p (scalarAt m x') x')
    rw [fees_at]
    simp only [scalarAt,PTm.subst_mul] at r ⊢
    exact r
  · exact .impI (outside _ _ hp.wk (le_trans cover.wk Prf.hyp0))

variable {Δ : List (Fm PTm 1)}

theorem tests (a E : ZB) (A m F : PTm 1) (B Y : PTm 2) (N C : PTm 1)
    (hn : Δ ⊢[PRAAx] nonzero (determinant A m))
    (h : Δ ⊢[PRAAx] checks a E A m F B Y (N+TerminalNewtonSource.extra (determinant A m)) (var 0)) :
    Δ ⊢[PRAAx] TerminalCorrectedGain.tests a (fees E one m) (m*F)
      (determinant A m) (m*F) m (N+TerminalNewtonSource.extra (determinant A m)) C (var 0) := by
  have full := charges (Γ := Δ) a E A m F B Y (N+TerminalNewtonSource.extra (determinant A m)) C (var 0)
  simp only [at_variable] at full
  exact full hn (TerminalNewtonSource.cover _ _) h

#print axioms tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalFees

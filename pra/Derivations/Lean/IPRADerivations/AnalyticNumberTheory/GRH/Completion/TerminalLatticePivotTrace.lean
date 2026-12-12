import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotHankel

/-! A single trace matrix, independent of p, determines the scalar
loss for every exceptional prime. Test only the orbit of the unit vector. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedPair (atInput)
open TerminalTraceRecovery (hankel subst_hankel subst_nonsingular)
open TerminalLatticeDescent (hankel_digits probes)
open TerminalStandardBasis (simple)
variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1) (g w : PTm 2) (T : PTm 1)

def traceLoss : PTm 2 := TerminalLatticeDescent.loss (var 0)
  (hankel (scalarAt T (var 1)) (scalarAt a.degree (var 1))) (scalarAt a.degree (var 1))

theorem traceLoss_at (p x : PTm n) :
    inst2 (traceLoss a T) p x =
      TerminalLatticeDescent.loss p (hankel (scalarAt T x) (scalarAt a.degree x)) (scalarAt a.degree x) := by
  simp only [inst2,traceLoss,TerminalLatticeDescent.subst_loss,subst_hankel,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def traceTest (p x : PTm n) :=
  let m := scalarAt a.degree x
  TerminalLocalCompanion.rows p (atInput a x).F m ⋏
    probes p (hankel (scalarAt T x) m) (chargedAction s τ h r a p x) m

theorem trace_digits (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular (scalarAt T x) (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] traceTest s τ h r a T p x) :
    Γ ⊢[PRAAx] digitTest s τ h r a p x (inst2 (traceLoss a T) p x) := by
  rw [traceLoss_at]
  unfold traceTest chargedAction at ht
  rw [TerminalWeightedPair.read r a x] at ht
  let b := atInput a x
  let k := scalarAt r x
  have len : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length b.F ≐ b.degree :=
    LeanProofs.IPRA.Foundations.MasterCertificate.sequence_length _ _ _
  have f := (b.input_at k hm).andE₂
  have hx := TerminalLatticeSpan.charged p b.F (b.H k) (directCost s τ h r p x) b.degree _ _
    hm len f.andE₁ f.andE₂ (direct_ratio s τ h r p x hp)
  exact hankel_digits _ _ _ _ _ _ _ _ hp hm len f.andE₁ hx ht.andE₁ hn ht.andE₂

def traceNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    traceTest s τ h r a T (var 0) z)

theorem all_trace_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular (scalarAt T x) (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] traceNeeded s P τ h r a g w T N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a (traceLoss a T)))) N x := by
  refine all_digits _ _ _ _ _ _ _ _ _ _ _ hm ?_
  unfold digitNeeded
  ipra_enter [hi,hp,bad] with [hm,hn] using [subst_scalarAt,subst_nonsingular]
  exact trace_digits s τ h r a T _ _ hp hm hn (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms traceLoss_at
#print axioms trace_digits
#print axioms all_trace_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

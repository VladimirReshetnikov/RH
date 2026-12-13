import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartTuples

/-! Use the original charge, the original Gram generator and the
original determinant program to schedule mixed observations for every
exceptional prime before choosing the finer grid. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeChart (coarse horizon request refinement tracks subst_tracks)
open TerminalTraceRecovery (hankel)
open TerminalStandardBasis (simple)
open TerminalLatticeMixed (charge cut readings measured)
open TerminalTraceGenerator (relation)
open TerminalGeneratorSchedule (traces)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (U : PTm 1)

def mixedLength (p x : PTm n) :=
  cut p (hankel (scalarAt (coarse U a.degree) x) (scalarAt a.degree x)) (scalarAt a.degree x)

def mixedCost : PTm 2 :=
  TerminalLatticeMixed.charge (chargedAction s τ h r a (var 0) (var 1)) (scalarAt a.degree (var 1))
    (mixedLength a U (var 0) (var 1))

def mixedBudget (N x : PTm n) := ap2 (sumF (mixedCost s τ h r a U)) N x

def mixedPrecision (N x H Q : PTm n) :=
  request (scalarAt U x) (scalarAt a.degree x) H Q + mixedBudget s τ h r a U N x

ipra_subst mixedLength [subst_scalarAt]
ipra_subst mixedBudget
ipra_subst mixedPrecision [subst_scalarAt]

theorem mixed_paid (N x p : PTm n) (hp : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] le (TerminalLatticeMixed.charge (chargedAction s τ h r a p x) (scalarAt a.degree x) (mixedLength a U p x))
      (mixedBudget s τ h r a U N x) := by
  have e : inst2 (mixedCost s τ h r a U) p x =
      TerminalLatticeMixed.charge (chargedAction s τ h r a p x) (scalarAt a.degree x) (mixedLength a U p x) := by
    simp only [inst2,mixedCost,TerminalLatticeMixed.subst_charge,subst_chargedAction,
      subst_scalarAt,subst_mixedLength,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← e]
  exact term_le_sum _ hp

def mixedReadings (N x B D : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    readings (var 0) (Syn.shift B) (chargedAction s τ h r a (var 0) z) m
      (mixedLength a U (var 0) z) (Syn.shift D))

theorem mixed_probes (N x B T K D : PTm n)
    (hb : Γ ⊢[PRAAx] length B ≐ scalarAt a.degree x)
    (hC : Γ ⊢[PRAAx] hankel (scalarAt (coarse U a.degree) x) (scalarAt a.degree x) ≐
      hankel T (scalarAt a.degree x))
    (hK : Γ ⊢[PRAAx] le (scalarAt a.degree x + scalarAt a.degree x) K)
    (e : Γ ⊢[PRAAx] tracks B T (scalarAt a.degree x) K D)
    (pay : Γ ⊢[PRAAx] le (mixedBudget s τ h r a U N x) D)
    (t : Γ ⊢[PRAAx] mixedReadings s P τ h r a g w U N x B D) :
    Γ ⊢[PRAAx] probesNeeded s P τ h r a g w (coarse U a.degree) N x := by
  unfold probesNeeded
  ipra_enter [hi,hp,bad] with [hb,hC,hK,e,pay] using [subst_scalarAt,subst_tracks]
  ipra_scope p sh Δ shifting [x,B,T,N,K,D]
  have u := mixed_paid s τ h r a U N' x' p hi
  exact measured p B' T' _ (chargedAction s τ h r a p x') _ K' D' hb hC hK e (le_trans u pay)
    (((t.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms mixed_paid
#print axioms mixed_probes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedOriginal

/-! Price the pure grid once from all prime indices below the
fixed cutoff. The joint sums still use the original mixed
precision. Only exceptional primes need to supply them. -/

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

open TerminalLatticeMixed (action funding samples fit direct pureData)
open TerminalGeneratorGap (divisor)
open TerminalCrossScalar (rows subst_rows)
open GaussianPolynomialMonicNorm (input subst_input)
open private subst_cost from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectProgram

def pureBody : PTm 2 :=
  let left := fstT (var 1)
  let right := sndT (var 1)
  pureCost s τ h r a U (var 0) (fstT left) (sndT left) (fstT right) (sndT right)

def purePrecision (N x H Q D : PTm n) :=
  D + ap2 (sumF (pureBody s τ h r a U)) N (pairT (pairT x H) (pairT Q D))

ipra_subst purePrecision

theorem pure_paid (p N x H Q D : PTm n) (hp : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] le (pureCost s τ h r a U p x H Q D) (purePrecision s τ h r a U N x H Q D) := by
  have e : Γ ⊢[PRAAx] inst2 (pureBody s τ h r a U) p (pairT (pairT x H) (pairT Q D)) ≐
      pureCost s τ h r a U p x H Q D := by
    ipra_eval [pureBody]
  exact le_trans (le_congr e (.eqRefl _) (term_le_sum _ hp)) (le_add_left _ _)

def gridReadings (N x B H D : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶
    primeSamples s τ h r a U (var 0) z (Syn.shift B) (Syn.shift H) (Syn.shift D))

theorem joint_of_grid (N x B H Q D : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hf : Γ ⊢[PRAAx] scalarAt a.modulus x ≐ relation (scalarAt U x) (scalarAt a.degree x))
    (g' : Γ ⊢[PRAAx] pureData (scalarAt U x) B (scalarAt a.degree x) H Q
      (purePrecision s τ h r a U N x H Q D))
    (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] gridReadings s P τ h r a g w U N x B H D) :
    Γ ⊢[PRAAx] jointReadings s P τ h r a g w U N x B (one+H) D := by
  unfold jointReadings
  ipra_enter [hi,hp,bad] with [hm,hf,g',hd] using [subst_scalarAt]
  ipra_scope p sh Δ shifting [x,B,H,Q,D,N]
  exact measured_at s τ h r a U p x' B' H' Q' D' _ hm hf g' hd
    (pure_paid s τ h r a U p N' x' H' Q' D' hi)
    (((e.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms joint_of_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

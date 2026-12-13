import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointHorizon

/-! Use all the entries of the original Hankel product. The
generator traces stop at degree 2m−2. No extension of the trace
sequence or second grid enters this column test. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra exports
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalTraceRecovery (hankel subst_nonsingular)
open TerminalLatticeJoint (rectangle charged_moments)
open TerminalLatticeMixed (action)
open TerminalLatticePolynomial (exactTraces annihilator adjusted subst_exactTraces subst_annihilator)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open TerminalStandardBasis (simple)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (T : PTm 1)

def primeRectangle (p x A d : PTm n) :=
  rectangle p (scalarAt T x) A (adjusted (directCost s τ h r p x) A (scalarAt a.D x) (scalarAt a.G x)
    (scalarAt a.Z x) d (scalarAt a.degree x) (scalarAt (a.auxiliary r) x))
    d (scalarAt a.degree x)

def rectangleNeeded (N x A d : PTm n) :=
  let z := Syn.shift x
  let m := scalarAt a.degree z
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) m) ⟶ primeRectangle s τ h r a T (var 0) z (Syn.shift A) (Syn.shift d))

theorem rectangle_moments (p x A d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular (scalarAt T x) (scalarAt a.degree x))
    (t : Γ ⊢[PRAAx] exactTraces A d (scalarAt T x) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x) A d (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] primeRectangle s τ h r a T p x A d) :
    Γ ⊢[PRAAx] moments p (hankel (scalarAt T x) (scalarAt a.degree x))
      (chargedAction s τ h r a p x) (scalarAt a.degree x) := by
  have e : scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) :=
    TerminalCrossScalar.subst_rows (fun _ => x) _ _
  have v : scalarAt (a.H r) x = TerminalCorrectedElement.element
      (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
      (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) :=
    TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _
  have ae : chargedAction s τ h r a p x =
      action (directCost s τ h r p x) (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) := by
    unfold chargedAction action
    rw [show scalarAt (a.A r) x = RationalMonicScalarNorm.multiplicationMatrix
      (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) from
      RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x) _ _ _]
  rw [ae,v,e]
  rw [e] at f
  exact charged_moments _ _ _ _ _ _ _ _ _ _ _ hd hm (sequence_length _ _ _) (TerminalCrossScalar.shaped _ _) hn t f b

theorem rectangle_columns (N x A d : PTm n)
    (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] TerminalTraceRecovery.nonsingular (scalarAt T x) (scalarAt a.degree x))
    (t : Γ ⊢[PRAAx] exactTraces A d (scalarAt T x) (scalarAt a.degree x))
    (f : Γ ⊢[PRAAx] annihilator (scalarAt a.F x) A d (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w T N x A d) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a T))) N x := by
  refine all_moments _ _ _ _ _ _ _ _ _ _ _ hm ?_
  unfold momentsNeeded
  ipra_enter [hi,hp,bad] with [hd,hm,hn,t,f] using [subst_scalarAt,subst_nonsingular,subst_exactTraces,subst_annihilator]
  rw [observation_at]
  exact rectangle_moments _ _ _ _ _ _ _ _ _ _ hd hm hn t f (((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms rectangle_moments
#print axioms rectangle_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

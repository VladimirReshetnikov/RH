import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicPositive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicCharged

/-! The reduced prime test uses only the original companion
and the charged multiplication matrix already used by the
column program. It reads m traces at each positive exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalIndexedMatrix (lift)
open TerminalIndexedCompanion (companion)
open TerminalLatticeBlocks (ascending)
open TerminalLatticeSource (integers)
open SignedGammaWindowSelection.Grid (subst_scalarAt)
open TerminalLatticeSource (subst_integers)
open TerminalLatticeBlocks (scaled_model)
open TerminalLatticeCyclic (action_matrix replace_product)
open TerminalLatticePolynomial (adjusted)
open TerminalLatticeDescent (limit)
open TerminalTraceRecovery (hankel)
open TerminalStandardBasis (simple)
open SpreadMatrixTrace (same flip)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2)

theorem charged_matrix (p x : PTm n) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] same (adjusted (directCost s τ h r p x)
        (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x))
        (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
        (scalarAt a.degree x) (scalarAt a.degree x) (scalarAt (a.auxiliary r) x))
      (lift (chargedAction s τ h r a p x) (scalarAt a.degree x)) (scalarAt a.degree x) (scalarAt a.degree x) := by
  unfold chargedAction
  rw [show scalarAt (a.A r) x = RationalMonicScalarNorm.multiplicationMatrix
        (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) from
        RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x) _ _ _,
      show scalarAt (a.H r) x = TerminalCorrectedElement.element
        (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
        (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) from
        TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _,
      show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) from
        TerminalCrossScalar.subst_rows (fun _ => x) _ _]
  exact scaled_model _ _ _ _ _ _ _ _ _ (action_matrix _ _ _ _ _ _ hm)

def shortTest (p x : PTm n) :=
  let m := scalarAt a.degree x
  TerminalLatticeCyclic.positive p (sourceOperator (scalarAt a.modulus x) m)
    (lift (chargedAction s τ h r a p x) m) m (limit p (hankel (scalarAt (arithmeticTable a) x) m) m)

def shortNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶ shortTest s τ h r a (var 0) z)

theorem short_rectangle (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] shortTest s τ h r a p x) :
    Γ ⊢[PRAAx] primeRectangle s τ h r a (arithmeticTable a) p x
      (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x)) (scalarAt a.degree x) :=
  replace_product _ _ _ _ _ _ _ (flip (charged_matrix s τ h r a p x hm))
    (TerminalLatticeCyclic.complete _ _ _ _ _ _ hp hm int b)

theorem short_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] shortNeeded s P τ h r a g w N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) N x := by
  refine arithmetic_columns _ _ _ _ _ _ _ _ _ _ hm int rank ?_
  unfold rectangleNeeded
  ipra_enter [hi,hp,bad] with [hm,int] using [subst_scalarAt,subst_integers]
  ipra_scope p sh Δ shifting [x]
  simp only [sourceOperator,TerminalIndexedMatrix.subst_lift,
    TerminalIndexedCompanion.subst_companion,TerminalLatticeBlocks.subst_ascending,subst_scalarAt]
  exact short_rectangle s τ h r a p x' hp hm int (((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms charged_matrix
#print axioms short_rectangle
#print axioms short_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

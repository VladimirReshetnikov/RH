import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCyclicMonic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksSingle

/-! A single monic relation on the charged quotient action at each
exceptional prime suffices for the arithmetic column construction. -/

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
open TerminalLatticeBlocks (satisfiesMonic)
open TerminalLatticeCyclic (product_traces)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2)

theorem charged_rectangle (p x : PTm n) (T : PTm 1)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (hW : Γ ⊢[PRAAx] satisfiesMonic p (dilate (directCost s τ h r p x)
      (scalarAt (a.A r) x) (scalarAt a.degree x)) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] primeRectangle s τ h r a T p x
      (sourceOperator (scalarAt a.modulus x) (scalarAt a.degree x)) (scalarAt a.degree x) := by
  rw [show scalarAt (a.A r) x = RationalMonicScalarNorm.multiplicationMatrix
        (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) from
        RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x) _ _ _,
      show scalarAt (a.H r) x = TerminalCorrectedElement.element
        (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
        (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) from
        TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _,
      show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) from
        TerminalCrossScalar.subst_rows (fun _ => x) _ _] at hW
  exact product_traces _ _ _ _ _ _ _ _ _ _ hp hm int hW

theorem charged_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] productMonicNeeded s P τ h r a g w N x (scalarAt (a.A r) x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) N x := by
  refine arithmetic_columns _ _ _ _ _ _ _ _ _ _ hm int rank ?_
  unfold rectangleNeeded
  ipra_enter [hi,hp,bad] with [hm,int] using [subst_scalarAt,subst_integers]
  have e := ((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  ipra_scope p sh Δ shifting [x]
  simp only [Syn.shift,subst_scalarAt] at e
  simp only [sourceOperator,TerminalIndexedMatrix.subst_lift,
    TerminalIndexedCompanion.subst_companion,TerminalLatticeBlocks.subst_ascending,subst_scalarAt]
  exact charged_rectangle s τ h r a p x' (arithmeticTable a) hp hm int e

#print axioms charged_rectangle
#print axioms charged_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

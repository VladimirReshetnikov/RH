import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeNeutral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChart

/-! If the global multipliers act as units, local arithmetic only
needs a chain for the original Gram determinant. The two signed fee
tables remain in the target lattice with their full multiplicities. -/

set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeUntwisted

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCoordinatePrice (scale)
open TerminalCorrectedElement (matrix)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same lift subst_same)
open TerminalLatticeMap (change_action)
open TerminalLatticeNeutral (neutral constant_one)
open TerminalLatticePath (steps power)
open TerminalLocalConstant (constant)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalStandardCutoff (shape subst_matrix)
open private source from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChart

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem change_steps {p X Y B U m P : PTm n} (e : Γ ⊢[PRAAx] same X Y m)
    (h : Γ ⊢[PRAAx] steps p Y B U m P) :
    Γ ⊢[PRAAx] steps p X B U m P := by
  unfold steps
  ipra_enter [hi] with [e] using [subst_same]
  exact change_action e (h.allOpen.wk.impE hi)

def isOne (F G m : PTm n) := same (action F G m) (lift (unit m) m) m

theorem of_constant (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] G ≐ constant scalarOne m) :
    Γ ⊢[PRAAx] isOne F G m := by
  unfold isOne
  ipra_rw [eq] using [subst_same,subst_action,TerminalIndexedMatrix.subst_lift,TerminalIndexedCompanion.subst_unit]
  exact constant_one _ _ hm

theorem paid (s : SourceData) (P τ h r : PTm 1) (G V : ZB)
    (a : TerminalCorrectedGram.Data 1) (p x b B T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] shape a x)
    (g : Γ ⊢[PRAAx] isOne (scalarAt a.F x) (scalarAt a.G x) (scalarAt a.degree x))
    (z : Γ ⊢[PRAAx] isOne (scalarAt a.F x) (scalarAt a.Z x) (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] nonzero (determinant b (scalarAt a.degree x)))
    (e : Γ ⊢[PRAAx] same (lift b (scalarAt a.degree x))
      (lift (entry B (scalarAt P x)) (scalarAt a.degree x)) (scalarAt a.degree x))
    (target : Γ ⊢[PRAAx] same (lift (entry B zero) (scalarAt a.degree x))
      (lift (product b (scale s P τ h r (a.auxiliary r) G V p x (scalarAt a.degree x)) (scalarAt a.degree x))
        (scalarAt a.degree x)) (scalarAt a.degree x))
    (maps : Γ ⊢[PRAAx] steps p (lift (multiplicationMatrix (scalarAt a.F x) (scalarAt a.D x)
      (scalarAt a.degree x)) (scalarAt a.degree x)) B T (scalarAt a.degree x) (scalarAt P x)) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) G V (a.A r) a.degree p x b := by
  unfold shape at f
  ipra_rcases f as ⟨hm,len,hf,hd,hg,_⟩
  have id := neutral (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
    (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) hm len hf hd hg g z
  have act := power p _ B T (scalarAt a.degree x) (scalarAt P x) hp (change_steps id maps)
  have eq : scalarAt (a.A r) x = matrix (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x)
      (scalarAt a.Z x) (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) :=
    subst_matrix (fun _ => x) _ _ _ _ _ _
  dsimp only [localAt]
  rw [eq]
  exact TerminalLatticePrice.paid s P τ h r (a.auxiliary r) G V p x _ b _ _ _ hp hn target (source e act)

#print axioms of_constant
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeUntwisted

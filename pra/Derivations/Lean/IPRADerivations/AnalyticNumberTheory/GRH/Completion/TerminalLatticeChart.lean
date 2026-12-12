import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeOrbit

/-! Use the actual field coefficients at an arbitrary scalar input.
The local data consist of two endpoint identities and integral
coordinates for unpowered D, G and Z. All powers, the signed price
and the replacement minors refer to the same rational action. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCoordinatePrice (scale)
open TerminalCorrectedElement (matrix)
open TerminalCrossScalar (shaped ready)
open TerminalGainPrice (at_variable)
open TerminalIndexedMatrix (lift same trans compose refl)
open TerminalLatticeMap (carries)
open TerminalLatticeOrbit (chain powered)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalStandardCutoff (subst_matrix shape)

structure Programs where
  bases : PTm 2
  intermediate : PTm 2
  gram : PTm 2
  gamma : PTm 2
  volume : PTm 2

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r : PTm 1) (G V : ZB)
  (a : TerminalCorrectedGram.Data 1) (q : Programs)

def packet (p x b : PTm n) :=
  let m := scalarAt a.degree x
  let u := a.auxiliary r
  let B := inst2 q.bases p x
  nonzero (determinant b m) ⋏
    same (lift b m) (lift (entry B (scalarAt P x)) m) m ⋏
    same (lift (entry B zero) m) (lift (product b (scale s P τ h r u G V p x m) m) m) m ⋏
    chain p (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x) m
      (scalarAt u x) B (inst2 q.intermediate p x) (inst2 q.gram p x) (inst2 q.gamma p x)
      (inst2 q.volume p x) (scalarAt P x)

private theorem source {p X b B L U m : PTm n} (e : Γ ⊢[PRAAx] same (lift b m) (lift B m) m)
    (h : Γ ⊢[PRAAx] carries p X B L U m) :
    Γ ⊢[PRAAx] carries p X b L U m :=
  .andI h.andE₁ (trans (compose (refl X m) e) h.andE₂)

theorem paid (p x b : PTm n) (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] shape a x)
    (cert : Γ ⊢[PRAAx] packet s P τ h r G V a q p x b) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) G V (a.A r) a.degree p x b := by
  unfold shape at f
  ipra_rcases f as ⟨hm,len,hf,hd,hg,hz⟩
  dsimp only [packet] at cert
  ipra_rcases cert as ⟨hn,e,target,maps⟩
  have act := powered p _ _ _ _ _ _ _ _ _ _ _ _ hp hm len hf hd hg hz maps
  have eq : scalarAt (a.A r) x = matrix (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x)
      (scalarAt a.Z x) (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) :=
    subst_matrix (fun _ => x) _ _ _ _ _ _
  dsimp only [localAt]
  rw [eq]
  exact TerminalLatticePrice.paid s P τ h r (a.auxiliary r) G V p x _ b _ _ _ hp hn target (source e act)

theorem field_shape {Δ : List (Fm PTm 1)} (hm : Δ ⊢[PRAAx] le one a.degree) :
    Δ ⊢[PRAAx] shape a (var 0) := by
  simp only [shape,at_variable]
  exact .andI hm (.andI (sequence_length _ _ _) (.andI (shaped _ _)
    (.andI (ready _ _ _ _ _ hm).andE₂.andE₂ (.andI (shaped _ _) (shaped _ _)))))

#print axioms paid
#print axioms field_shape

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

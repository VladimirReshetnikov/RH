import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardTail

/-! The exceptional primes of the basis selector lie below the far
cutoff or meet a coefficient denominator or a negative correction.
All four coefficient lists refer to the same monic field. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open RationalMonicScalarNorm (subst_multiplicationMatrix)
open RationalMonicSplitProduct (subst_productRemainder)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedElement (matrix element)
open TerminalCrossScalar (shaped ready)
open TerminalGainPrice (at_variable)
open TerminalLocalCompanion (rows subst_rows)
open TerminalLocalRemainder (subst_iterate)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple subst_simple)
open TerminalStandardTail (credit subst_credit valid subst_valid paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r : PTm 1) (G V : ZB) (a : TerminalCorrectedGram.Data 1)

ipra_subst element [subst_productRemainder,subst_iterate,RationalGaussianEmbedding.subst_scalarOne]
ipra_subst matrix [subst_multiplicationMatrix,subst_element]

def shape (x : PTm n) :=
  let d := scalarAt a.degree x
  le one d ⋏ length (scalarAt a.F x) ≐ d ⋏ rowShape (scalarAt a.F x) d zero ⋏
    rowShape (scalarAt a.D x) d zero ⋏ rowShape (scalarAt a.G x) d zero ⋏
    rowShape (scalarAt a.Z x) d zero

def clean (p x : PTm n) :=
  let d := scalarAt a.degree x
  rows p (scalarAt a.F x) d ⋏ rows p (scalarAt a.D x) d ⋏
    rows p (scalarAt a.G x) d ⋏ rows p (scalarAt a.Z x) d ⋏
    credit (a.auxiliary r) G V p x d

ipra_subst shape [subst_length,subst_rowShape,subst_scalarAt]
ipra_subst clean [subst_rows,subst_credit,subst_scalarAt]

theorem at_prime (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ok : Γ ⊢[PRAAx] valid s x) (b : Γ ⊢[PRAAx] shape a x)
    (bad : Γ ⊢[PRAAx] neg (simple s P τ h r (a.auxiliary r) G V p x
      (scalarAt (a.A r) x) (scalarAt a.degree x))) :
    Γ ⊢[PRAAx] lt p (scalarAt s.far x) ⋎ neg (clean r G V a p x) := by
  ipra_rcases lt_or_le p (scalarAt s.far x) as small | late with *
  · exact .orI₁ small
  refine .orI₂ ?_
  ipra_enter [cl] with [hp,bad,b,ok,late]
  unfold clean at cl
  ipra_rcases cl as ⟨f,d,g,z,fees⟩
  unfold shape at b
  ipra_rcases b as ⟨hm,len,hf,hd,hg,hz⟩
  have int := TerminalStandardProduct.corrected p _ _ _ _ _ (scalarAt (a.auxiliary r) x)
    hp hm len hf hd hg hz f d g z
  apply bad.impE
  have eq : scalarAt (a.A r) x = matrix (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x)
      (scalarAt a.Z x) (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) :=
    subst_matrix (fun _ => x) _ _ _ _ _ _
  rw [eq]
  exact paid _ _ _ _ _ _ _ _ _ _ _ _ ok late int fees

def support :=
  let x := Syn.shift (var 0 : PTm 1)
  let p := var 0
  Fm.all (prime p ⟶ neg (simple s P τ h r (a.auxiliary r) G V p x
    (scalarAt (a.A r) x) (scalarAt a.degree x)) ⟶
    (lt p (scalarAt s.far x) ⋎ neg (clean r G V a p x)))

theorem primes {Δ : List (Fm PTm 1)}
    (ok : Δ ⊢[PRAAx] valid s (var 0)) (hm : Δ ⊢[PRAAx] le one a.degree) :
    Δ ⊢[PRAAx] support s P τ h r G V a := by
  have b : Δ ⊢[PRAAx] shape a (var 0) := by
    simp only [shape,at_variable]
    exact .andI hm (.andI (sequence_length _ _ _) (.andI (shaped _ _)
      (.andI (ready _ _ _ _ _ hm).andE₂.andE₂ (.andI (shaped _ _) (shaped _ _)))))
  dsimp only [support]
  ipra_enter [hp,bad] with [ok,b] using [subst_valid,subst_shape]
  exact at_prime _ _ _ _ _ _ _ _ _ _ hp ok b bad

#print axioms primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardCutoff

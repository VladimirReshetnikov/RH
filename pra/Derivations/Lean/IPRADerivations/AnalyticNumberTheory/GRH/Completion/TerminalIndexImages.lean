import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexContainment

/-! Pure integral lattice tests at the two exact effective index
allowances and the signed paired gain. All coordinate rescaling is
computed here. The global corrected action is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalPrimeValuation (ratio nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexEffective (request)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (mul)
open TerminalLatticeMap (carries)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r : PTm 1)

def gainFactor (p x : PTm n) :=
  let k := scalarAt r x
  power (scalar p (-s.rounded.val p x)) (k+k)

def images (a : Data n) (p x L R C d J e B T U W : PTm n) :=
  let c := ratio p (request s one τ h p x) zero
  let k := scalarAt r x
  let m := a.degree
  nonzero (determinant B m) ⋏ identity a k L R C d J e ⋏
  carries p (mul (scaleMatrix (gainFactor s r p x) m) (action a.F (changed a L R).D m) m) B B T m ⋏
  inside p c (action a.F (det a k C d) m) B U m ⋏ inside p c (action a.F (det a k J e) m) B W m

theorem local_images (g v : PTm 2) (a : Data 1) (p x L R C d J e B T U W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (src : Γ ⊢[PRAAx] images s τ h r (atInput a x) p x L R C d J e B T U W) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree p x B := by
  let z := atInput a x
  let m := z.degree
  let k := scalarAt r x
  let c := request s one τ h p x
  let q := power (scalar p (s.rounded.val p x)) (k+k)
  dsimp only [images] at src
  ipra_rcases src as ⟨hn,f,y,l,b⟩
  have scale := reciprocal p c zero hp
  have t := gain_of_inside p (gainFactor s r p x) q (action z.F (changed z L R).D m)
    B T m hp (reciprocal_power p (k+k) (s.rounded.val p x) hp) y
  have left := pull_of_inside p _ _ (action z.F (det z k C d) m) B U m hp scale l
  have right := pull_of_inside p _ _ (action z.F (det z k J e) m) B W m hp scale b
  exact local_basis s P τ h r g v a p x L R C d J e B (dilate q T m)
    (dilate (ratio p zero c) U m) (dilate (ratio p zero c) W m) hp hm hn f t left right

#print axioms local_images

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

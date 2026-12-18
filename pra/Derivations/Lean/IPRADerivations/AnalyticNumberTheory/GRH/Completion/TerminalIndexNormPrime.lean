import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormTotal

/-! # Corrected norm at a single prime

The local gain applies to the Gram determinant alone. The auxiliary
and volume charges bound the valuations of their field norms. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (value nonzero)
open RationalScalarDeterminantGaussianEmbedding (subst_determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalEmbeddingCost (blend lift)
open TerminalEmbeddingSource (fees)
open TerminalIndexEffective (request)
open TerminalIndexTable (table row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gram (p k c : PTm n) (a : ZT n) (z : Data n) :=
  zle (-(value p (norm z.F z.D z.degree)))
    (ZT.ofNat z.degree*(ZT.ofNat (two*c)-ZT.ofNat (two*k)*a))

def regular (z : Data n) :=
  nonzero (norm z.F z.D z.degree) ⋏ nonzero (norm z.F z.G z.degree) ⋏ nonzero (norm z.F z.Z z.degree)

theorem valuation (z : Data n) (p k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one z.degree)
    (h : Γ ⊢[PRAAx] regular z) :
    Γ ⊢[PRAAx] ZT.eq (value p (z.q k)) (value p (norm z.F z.D z.degree) +
      ZT.ofNat (z.auxiliary k)*value p (norm z.F z.G z.degree)+value p (norm z.F z.Z z.degree)) :=
  (TerminalCorrectedElement.valuation p z.F z.D z.G z.Z z.degree (z.auxiliary k) hp hm
    (sequence_length _ _ _) (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _)
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂).andE₂

variable (s : SourceData) (P τ h r : PTm 1) (G V : ZB) (a : Data 1)

def correction (p x : PTm n) :=
  let z := atInput a x
  let S := ZT.ofNat (scalarAt P x)
  zle (-(S*value p (norm z.F z.G z.degree))) ((fees G one a.degree).val p x) ⋏
  zle (-(S*value p (norm z.F z.Z z.degree))) ((fees V one a.degree).val p x)

def test (p x : PTm n) :=
  regular (atInput a x) ⋏
  gram p (scalarAt r x) (request s one τ h p x) (s.rounded.val p x) (atInput a x) ⋏
  correction P G V a p x

theorem read_q (x : PTm n) : scalarAt (a.q r) x = (atInput a x).q (scalarAt r x) := by
  unfold Data.q
  rw [show scalarAt (RationalScalarDeterminantGaussianEmbedding.determinant (a.A r) a.degree) x =
    RationalScalarDeterminantGaussianEmbedding.determinant (scalarAt (a.A r) x) (scalarAt a.degree x)
      by simp only [scalarAt,subst_determinant], TerminalWeightedPair.read]
  rfl

theorem read_aux (x : PTm n) : (atInput a x).auxiliary (scalarAt r x) = scalarAt (a.auxiliary r) x := by
  simp only [Data.auxiliary,atInput,scalarAt,PTm.subst_monus]

def combined := fees (blend (table s P (τ*h)) G V (lift (a.auxiliary r))) one a.degree

theorem at_prime (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (cap : Γ ⊢[PRAAx] le (request s P τ h p x) (row s P (τ*h) p x))
    (t : Γ ⊢[PRAAx] test s P τ h r G V a p x) :
    let C := ZT.ofNat (scalarAt (a.degree*P) x)
    Γ ⊢[PRAAx] zle (-(C*value p (scalarAt (a.q r) x)))
      (ZT.ofNat (scalarAt a.degree x)*((combined s P τ h r G V a).val p x-C*(copiesAt s r).val p x)) := by
  have e := valuation (atInput a x) p (scalarAt r x) hp hm t.andE₁
  rw [read_aux] at e
  have f := sum_at (Γ := Γ) s P (τ*h) a.degree (a.auxiliary r) G V p x
  have cap' := le_congr (TerminalIndexSplit.request_scale s P τ h p x).eqSymm (.eqRefl _) cap
  have step : scalarAt (a.degree*P) x = scalarAt a.degree x * scalarAt P x := by
    simp only [scalarAt,PTm.subst_mul]
  dsimp only
  rw [read_q,step]
  exact combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e f (TerminalEffectivePrice.copied s r p x)
    cap' t.andE₂.andE₁ t.andE₂.andE₂.andE₁ t.andE₂.andE₂.andE₂

#print axioms valuation
#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

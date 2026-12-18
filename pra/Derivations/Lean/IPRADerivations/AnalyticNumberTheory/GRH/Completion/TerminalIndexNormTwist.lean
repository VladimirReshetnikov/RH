import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormRows

/-! # Local twists of the two norm factors

Keep the corrected determinant in the product formula fixed. At each
prime replace the two auxiliary factors by the chosen local ones.
Their norm ratios account for the full difference in valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalDivision (divide)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value)
open RationalValuationColumn (chargesAt totalAt)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalEmbeddingSource (fees)
open TerminalGainPrice (at_shift)
open TerminalIndexEffective (request)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (copiesAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twist (a : Data n) (g v : PTm n) := {a with gamma := g, volume := v}

def ratio (a : Data n) (b c : PTm n) :=
  divide (norm a.F (TerminalCrossScalar.rows b a.degree) a.degree)
    (norm a.F (TerminalCrossScalar.rows c a.degree) a.degree)

theorem change (a : Data n) (p k g v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hn : Γ ⊢[PRAAx] nonzero (a.q k))
    (hg : Γ ⊢[PRAAx] nonzero (ratio a a.gamma g))
    (hv : Γ ⊢[PRAAx] nonzero (ratio a a.volume v)) :
    let y := (twist a g v).q k
    Γ ⊢[PRAAx] nonzero y ⋏ ZT.eq (value p (a.q k)) (value p y +
      ZT.ofNat (a.auxiliary k)*value p (ratio a a.gamma g)+value p (ratio a a.volume v)) :=
  RationalMonicPowerProduct.change_factors p a.F a.D a.G a.Z (twist a g v).G
    (twist a g v).Z a.degree (a.auxiliary k) hp hm (sequence_length _ _ _) (shaped _ _)
    (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _) (shaped _ _) (shaped _ _) hn hg hv

def gain (a : Data n) (p k c : PTm n) (w : ZT n) :=
  zle (-(value p (a.q k))) (ZT.ofNat a.degree*(ZT.ofNat (two*c)-ZT.ofNat (two*k)*w))

variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g v : PTm 2)

def gammaRatio := let b := atInput a (var 1 : PTm 2); ratio b b.gamma g
def volumeRatio := let b := atInput a (var 1 : PTm 2); ratio b b.volume v

def twistTest :=
  let p : PTm 2 := var 0
  let x : PTm 2 := var 1
  let b := twist (atInput a x) g v
  nonzero (gammaRatio a g) ⋏ nonzero (volumeRatio a v) ⋏
    (nonzero (b.q (Syn.shift r)) ⟶
      gain b p (Syn.shift r) (request s one τ h p x) (s.rounded.val p x))

private theorem charge {Δ : List (Fm PTm 2)} (G : PTm 2)
    (hm : Δ ⊢[PRAAx] le one (Syn.shift a.degree)) :
    Δ ⊢[PRAAx] zle (-(ZT.ofNat (Syn.shift P)*value (var 0) G))
      ((fees (chargesAt G P) one a.degree).val (var 0) (var 1)) := by
  have e := totalAt G P a.degree (var 0) (var 1) (Γ := Δ) (by rw [at_shift]; exact hm)
  rw [at_shift,inst2_vars] at e
  ipra_zle 0 with ZT.toZ_eq e

theorem twist_at_prime {Δ : List (Fm PTm 2)} (hp : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one (Syn.shift a.degree))
    (hn : Δ ⊢[PRAAx] nonzero (Syn.shift (a.q r)))
    (cap : Δ ⊢[PRAAx] le (request s P τ h (var 0) (var 1)) (row s P (τ*h) (var 0) (var 1)))
    (t : Δ ⊢[PRAAx] twistTest s τ h r a g v) :
    let C := ZT.ofNat (Syn.shift (a.degree*P))
    let E := combined s P τ h r (chargesAt (gammaRatio a g) P) (chargesAt (volumeRatio a v) P) a
    Δ ⊢[PRAAx] zle (-(C*value (var 0) (Syn.shift (a.q r))))
      (ZT.ofNat (Syn.shift a.degree)*(E.val (var 0) (var 1)-C*(copiesAt s r).val (var 0) (var 1))) := by
  intro C E
  dsimp only [twistTest] at t
  ipra_rcases t as ⟨hg,hv,localGain⟩
  have eq := read_q r a (var 1 : PTm 2)
  rw [at_shift,at_shift] at eq
  rw [eq] at hn ⊢
  have e := change (atInput a (var 1)) (var 0) (Syn.shift r) g v hp
    (by change Δ ⊢[PRAAx] le one (scalarAt a.degree (var 1)); rw [at_shift]; exact hm) hn hg hv
  have aux := read_aux r a (var 1 : PTm 2)
  simp only [at_shift] at aux
  have f := sum_at (Γ := Δ) s P (τ*h) a.degree (a.auxiliary r)
    (chargesAt (gammaRatio a g) P) (chargesAt (volumeRatio a v) P) (var 0) (var 1)
  have mul := TerminalIndexSplit.request_scale (Γ := Δ) s P τ h (var 0) (var 1)
  rw [at_shift] at mul
  have cap' := le_congr mul.eqSymm (.eqRefl _) cap
  have gain' := localGain.impE e.andE₁
  unfold gain at gain'
  rw [show (twist (atInput a (var 1 : PTm 2)) g v).degree = Syn.shift a.degree from at_shift _] at gain'
  have q := e.andE₂
  rw [aux] at q
  have copied := TerminalEffectivePrice.copied (Γ := Δ) s r (var 0) (var 1)
  rw [at_shift] at copied
  simp only [at_shift] at f
  unfold C
  rw [show Syn.shift (a.degree*P) = Syn.shift a.degree*Syn.shift P by simp only [Syn.shift,PTm.subst_mul]]
  exact combine (Syn.shift a.degree) (Syn.shift P) (Syn.shift r) (Syn.shift (a.auxiliary r))
    _ _ _ _ _ _ _ _ _ _ _ q f copied cap' gain'
    (charge P a _ hm) (charge P a _ hm)

#print axioms change
#print axioms twist_at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

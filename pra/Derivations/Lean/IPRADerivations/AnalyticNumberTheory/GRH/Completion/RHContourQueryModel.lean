import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryCompare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryStages
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortBounds

/-! At every vertex of the right mesh, the two actual split root lists
and the fixed-grid sum give the same estimate. No comparison with an
auxiliary principal character or an unrounded Euler sum is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryModel

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open FarRightValue (windowSide)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalMetric (distanceBounded)
open MellinTwistPrincipal (principalName)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourMellinModel (model regular normalizer error)
open RHContourMellinTablePayment (comparisonBits)
open RHContourPrincipalColumn (cap)
open RHContourPrincipalPayment (principal)
open RHContourQuery (fixed atPoint lift argument)
open RHContourQueryStages (guards)
open RHContourShortGrid (precision principalClock cutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (nameClock)
open WeightedContourNode (chartModel)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartPoint chartPole)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q d J : PTm n) := error q d J (cap q J)

theorem model_at (qF dF bF rF extraF : PTm 1) (x J k L K rb κ m a j : PTm n) :
    let q := scalarAt qF x
    let d := scalarAt dF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let extra := scalarAt extraF x
    let g := fixed qF dF bF rF extraF
    let z := centeredVertex J b one a j
    let y := atPoint x a j
    let Q := sum (nodeBody g g.logClock (argument bF) (lift bF*lift bF)) (panels g (cutoff q b r) y) y
    let f := normalizer q
    let r0 := chartOrigin J
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) →
    (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le (two*b) a) →
    (Γ ⊢[PRAAx] le a (num 3*b)) → (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] guards q d J k L m) → (Γ ⊢[PRAAx] le (succ m) r) →
    (Γ ⊢[PRAAx] le (succ (comparisonBits q m)) extra) →
    (Γ ⊢[PRAAx] distanceBounded
      (chartModel K rb κ f r0 (regular q J k L) (twistedRoots q d J k) z)
      (windowSide K (chartPole r0 rb) κ f (chartPoint r0 z) Q)
      (cost q d J) (unit m)) := by
  intro q d b r extra g z y Q f r0 hq hd odd cop hb lo hi vert stages hr hx
  simp only [guards] at stages
  ipra_rcases stages as ⟨hk,hL,hm,hk',late,own,twist,hp⟩
  have read := RHContourQueryCompare.compare qF dF bF rF extraF x a j hq hd odd cop hb lo hi vert
  have clock := RHContourShortBounds.later q d b r extra _ hx
  have raw := principal q J L m (principalClock b r) b a j hq hb lo hi vert hL hm
    (by ipra_le! with [hr] using [principalClock]) hp
  exact model q d J k L m r a b j (nameClock (precision q d b r extra) b) K rb κ
    (principalName q a b j one (principalClock b r)) Q (cap q J) hq hd odd cop hb lo hi vert
    hk hk' hL late own twist clock hr (sum_canonical _ _ _) read raw

#print axioms model_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryModel

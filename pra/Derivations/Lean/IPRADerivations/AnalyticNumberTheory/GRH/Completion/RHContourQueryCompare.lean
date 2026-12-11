import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuery

/-! Read the short-grid comparison at any pair of vertex indices.
The error, cutoff and observation clock depend only on the external
parameter. The point programs read the two additional fields. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryCompare

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum)
open GeneratedExponentTables (count)
open MellinBridgePower (atomFactor)
open MellinTwistPrincipal (principalName)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrimeRemainderMellinPrimeTranspose (nodeBody)
open RHContourQuery (atPoint base lift fixed column row argument lifted column_at row_at)
open RHContourShortCompare (spectralPoint)
open RHContourShortGrid (precision principalClock cutoff)
open SignedGammaWindowSelection.Grid (scalarAt)
open StageOneOverlapClassSum (nameClock)
open WideRightNames (characterNames twistedNames)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def comparison (g : Grid) (z B : PTm 1) (x q d b r extra a j : PTm n) :=
  let s := nameClock (precision q d b r extra) b
  let I := atomFactor (spectralPoint a b j) (b*b)
  distanceBounded
    (qmul (StandardGaussianFiniteFolds.naturalPoint (succ (count q)))
      (sum (nodeBody g g.logClock z B) (panels g (cutoff q b r) x) x))
    (qmul I (qsub (qadd (characterNames q d s a b j (b*one)) (principalName q a b j one (principalClock b r)))
      (twistedNames q d s a b j (b*one)))) one (unit r)

ipra_subst comparison [characterNames,twistedNames,principalName,atomFactor,
  PrincipalRightVaryingMomentName.subst_input,NonprincipalExponentCoefficient.subst_naturalPoint]

private theorem transport (g : Grid) (z B : PTm 1) {x q d b r extra a j q' d' b' r' extra' a' j' : PTm n}
    (hq : Γ ⊢[PRAAx] q ≐ q') (hd : Γ ⊢[PRAAx] d ≐ d') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hr : Γ ⊢[PRAAx] r ≐ r') (he : Γ ⊢[PRAAx] extra ≐ extra')
    (ha : Γ ⊢[PRAAx] a ≐ a') (hj : Γ ⊢[PRAAx] j ≐ j')
    (h : Γ ⊢[PRAAx] comparison g z B x q d b r extra a j) :
    Γ ⊢[PRAAx] comparison g z B x q' d' b' r' extra' a' j' := by
  ipra_transport h with [hq,hd,hb,hr,he,ha,hj]

theorem compare (qF dF bF rF extraF : PTm 1) (x a j : PTm n) :
    let q := scalarAt qF x
    let d := scalarAt dF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let extra := scalarAt extraF x
    let g := fixed qF dF bF rF extraF
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) →
    (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le (two*b) a) →
    (Γ ⊢[PRAAx] le a (num 3*b)) → (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] comparison g (argument bF) (lift bF*lift bF) (atPoint x a j) q d b r extra a j) := by
  intro q d b r extra g hq hd odd cop hb lo hi vert
  have eq := lifted (Γ := Γ) qF x a j
  have ed := lifted (Γ := Γ) dF x a j
  have eb := lifted (Γ := Γ) bF x a j
  have ea := column_at (Γ := Γ) x a j
  have ej := row_at (Γ := Γ) x a j
  refine transport g _ _ eq ed eb (lifted rF x a j) (lifted extraF x a j) ea ej ?_
  refine RHContourShortCompare.compare (lift qF) (lift dF) (lift bF) (lift rF) (lift extraF)
    column row (atPoint x a j) (le_congr (.eqRefl _) eq.eqSymm hq) ?_ ?_ ?_
    (le_congr (.eqRefl _) eb.eqSymm hb) (le_congr (congrMul (.eqRefl _) eb.eqSymm) ea.eqSymm lo)
    (le_congr ea.eqSymm (congrMul (.eqRefl _) eb.eqSymm) hi)
    (le_congr ej.eqSymm (congrMul (.eqRefl _) eb.eqSymm) vert)
  · ipra_rw [ed]
    exact hd
  · ipra_rw [ed]
    exact odd
  · ipra_rw [eq,ed]
    exact cop

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryCompare

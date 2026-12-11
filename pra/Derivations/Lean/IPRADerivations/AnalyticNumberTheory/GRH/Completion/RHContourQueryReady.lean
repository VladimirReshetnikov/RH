import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourShortReady

/-! The same accuracy and row estimates are available at the fixed
input and at any encoded vertex. No quantitative hypothesis depends
on the vertex indices. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryReady

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourEnvelope (size)
open RHContourLaplaceSeed (denominator)
open RHContourMellinGrid (ready)
open RHContourMellinPayment (cost)
open RHContourQuery (fixed atPoint lift lifted)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourShortCosts (weight degree_paid)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff clock_paid)
open RHContourShortReady (rowCost digits floor)
open RHContourTaylorPayment (scale)
open RHContourWindow (Window)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem move (g : Grid) (x k M m : PTm n) {l l' : PTm n} (hl : Γ ⊢[PRAAx] l ≐ l')
    (h : Γ ⊢[PRAAx] ready g (panels g (pw (unit l) one) x) x k M l m) :
    Γ ⊢[PRAAx] ready g (panels g (pw (unit l') one) x) x k M l' m := by
  ipra_transport h with [hl]

theorem at_vertex (qF dF bF rF extraF : PTm 1) (x a j M k m : PTm n) :
    let g := fixed qF dF bF rF extraF
    let z := atPoint x a j
    let q := scalarAt qF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let l := bits q b r
    (Γ ⊢[PRAAx] le (cost M l m) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le (RHContourMellinTaylor.order M l m) k) →
    (Γ ⊢[PRAAx] ready g (panels g (cutoff q b r) z) z k M l m ⋏ le m (scalarAt g.logClock z)) := by
  intro g z q b r l hc hk
  let q' := scalarAt (lift qF) z
  let b' := scalarAt (lift bF) z
  let d' := scalarAt (lift dF) z
  let r' := scalarAt (lift rF) z
  let e' := scalarAt (lift extraF) z
  have eq := lifted (Γ := Γ) qF x a j
  have eb := lifted (Γ := Γ) bF x a j
  have er := lifted (Γ := Γ) rF x a j
  have ex := lifted (Γ := Γ) extraF x a j
  have hl : Γ ⊢[PRAAx] bits q' b' r' ≐ l := by
    unfold l
    ipra_congr! with [eq,eb,er]
  have he : Γ ⊢[PRAAx] le (cost M (bits q' b' r') m) e' :=
    le_congr (by ipra_congr! with [hl.eqSymm]) ex.eqSymm hc
  have hd : Γ ⊢[PRAAx] le (RHContourMellinTaylor.order M (bits q' b' r') m) k :=
    le_congr (by ipra_congr! with [hl.eqSymm]) (.eqRefl _) hk
  have gridReady := RHContourMellinShort.ready_at (lift qF) (lift dF) (lift bF) (lift rF) (lift extraF)
    z M k m he hd
  have log := (RHContourShortGrid.read (Γ := Γ) (lift qF) (lift dF) (lift bF) (lift rF) (lift extraF)
    z).andE₂.andE₂.andE₁
  exact .andI (move g z k M m hl gridReady) (le_trans (le_trans (le_add_left _ _) he)
    (le_congr (.eqRefl _) log.eqSymm (le_trans (le_add_left _ _) (clock_paid q' d' b' r' e'))))

theorem paid (qF dF bF rF extraF : PTm 1) (x a j : PTm n) (w : Window n) (B C A W : PTm n) :
    let g := fixed qF dF bF rF extraF
    let z := atPoint x a j
    let q := scalarAt qF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let l := bits q b r
    let N := panels g (cutoff q b r) z
    let m := digits w B C l
    let M := size w.J w.H
    (Γ ⊢[PRAAx] le (floor w q A C) B) →
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] le (binaryLength b+r) (A*scale w B)) →
    (Γ ⊢[PRAAx] le (cost M l m) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le W (weight C l)) →
    (Γ ⊢[PRAAx] ready g N z (degree w B) M l m ⋏ le m (scalarAt g.logClock z) ⋏
      le (N*(W*num 11)) (nodeDen g z*unit m) ⋏
      le (N*(W*num 5)*(num 4*denominator w.J w.H w.f (succ (seedPrecision w B)))) (nodeDen g z*unit m)) := by
  intro g z q b r l N m M hc hb ha he hw
  have deg := degree_paid w B M q A b r C (rowCost w.J w.H w.f) hc hb ha
  have h := at_vertex qF dF bF rF extraF x a j M (degree w B) m he deg
  have hn : Γ ⊢[PRAAx] le N (unit l*nodeDen g z) :=
    le_trans (le_trans (le_add_left _ _) (le_add_left _ _)) h.andE₁.andE₁
  exact .andI h.andE₁ (.andI h.andE₂
    (RHContourShortReady.rows N _ W C w.J w.H w.f l (seedPrecision w B) hn hw))

#print axioms at_vertex
#print axioms paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryReady

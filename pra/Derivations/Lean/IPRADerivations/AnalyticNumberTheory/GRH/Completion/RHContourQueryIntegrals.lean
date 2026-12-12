import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryIntegralClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinExplicitVertex

/-! Pay all three explicit terms on the same mesh and under both
vertex quantifiers. Only the norms of the two fixed coefficients enter
the numerator of the error. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryIntegrals

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightLinks (natural_reciprocal_bound)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open RHContourMellinExplicitCompare (cost)
open RHContourMellinModel (normalizer)
open RHContourQuery (atPoint fixed argument argument_at lift)
open RHContourQueryIntegralClocks (barrier profile)
open RHContourQueryPower (square)
open RHContourQueryReserve (reserve)
open RHContourQuerySeed (parts)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (qF dF bF rF extraF : PTm 1)

ipra_subst cost

theorem at_vertex (x J t C E K κ m A H a j : PTm n) :
    let q := scalarAt qF x
    let b := scalarAt bF x
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le one E) → (Γ ⊢[PRAAx] le C E) →
    (Γ ⊢[PRAAx] bounded K A one) → (Γ ⊢[PRAAx] bounded κ H one) →
    (Γ ⊢[PRAAx] scalarAt rF x ≐ succ m) →
    (Γ ⊢[PRAAx] le (reserve q b m) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le (barrier q b m) t) →
    (Γ ⊢[PRAAx] le (two*b) a) → (Γ ⊢[PRAAx] le a (num 3*b)) →
    (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] parts qF dF bF rF extraF x J t C E K κ m (cost A H) a j) := by
  intro q b hb hE hC hK hκ hr he ht lo hi vert
  let g := fixed qF dF bF rF extraF
  let y := atPoint x a j
  let r := scalarAt rF x
  let T := cutoff q b r
  let L := bits q b r
  have h := RHContourQueryRead.clocks qF dF bF rF extraF x a j m hr
  have pay := RHContourQueryIntegralClocks.at_vertex qF dF bF rF extraF x a j m hr he
  simp only [profile] at pay
  ipra_rcases pay as ⟨room,clk,tclk,ml,late,low,fine,tail,mesh₀,mesh₁,meshLog,paid,lP⟩
  have hT := le_trans (unit_positive m) fine
  have cap : Γ ⊢[PRAAx] le T (unit L) := le_congr (Common.pw_one _).eqSymm (.eqRefl _) (le_refl _)
  apply RHContourQueryRead.as_parts qF dF bF rF extraF x J t C E K κ m (cost A H) a j hb hE
  exact RHContourMellinExplicitVertex.at_vertex g (argument bF) (lift bF*lift bF)
    T L y m (barrier q b m) t a b j C E K κ (normalizer q) A H h.andE₁ hT hb lo hi vert
    (argument_at bF x a j) (square bF x a j) hE hC hK hκ (natural_reciprocal_bound (count q))
    room clk tclk ml late low fine tail cap mesh₀ mesh₁ meshLog paid lP ht h.andE₂.andE₂.andE₂

theorem integrals (x J t C E K κ m A H : PTm n) :
    let q := scalarAt qF x
    let b := scalarAt bF x
    (Γ ⊢[PRAAx] le one b) → (Γ ⊢[PRAAx] le one E) → (Γ ⊢[PRAAx] le C E) →
    (Γ ⊢[PRAAx] bounded K A one) → (Γ ⊢[PRAAx] bounded κ H one) →
    (Γ ⊢[PRAAx] scalarAt rF x ≐ succ m) →
    (Γ ⊢[PRAAx] le (reserve q b m) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le (barrier q b m) t) →
    (Γ ⊢[PRAAx] RHContourQueryVertices.integrals qF dF bF rF extraF x J t C E K κ m (cost A H)) := by
  intro q b hb hE hC hK hκ hr he ht
  unfold RHContourQueryVertices.integrals
  ipra_enter [lo,hi] with [hb,hE,hC,hK,hκ,hr,he,ht] using [q,b,subst_scalarAt]
  unfold RHContourQueryVertices.inColumn
  ipra_enter [vert] with [hb,hE,hC,hK,hκ,hr,he,ht,lo,hi] using [subst_scalarAt]
  exact at_vertex qF dF bF rF extraF _ _ _ _ _ _ _ _ _ _ _ _
    hb hE hC hK hκ hr he ht lo hi vert

#print axioms at_vertex
#print axioms integrals

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryIntegrals

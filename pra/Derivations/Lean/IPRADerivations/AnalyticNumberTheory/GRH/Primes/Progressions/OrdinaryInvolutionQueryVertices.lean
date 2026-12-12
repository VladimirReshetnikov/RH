import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionQueryWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryVertices

/-! The fixed ordinary chart supplies the selected prime, both stages
and the Taylor budget for every vertex. What remains is the signed row
bound and the explicit quadrature of the three elementary integrals. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule

open_ipra
open LeanProofs.IPRA.Analysis
open DecayGridConcrete (scalarAt_var)
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionVertexEndpoint (comparisons)
open PrimeRemainderCenterName (source)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHContourMellinDomination (weights)
open RHContourMellinModel (regular normalizer)
open RHContourMellinSample (demand)
open RHContourMellinWindow (polynomial)
open RHContourQuery (fixed base)
open RHContourQueryModel (cost)
open RHContourQuerySeed (clocks)
open RHContourQueryVertices (integrals)
open RHContourRoundedSeed (vertices)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourShortCosts (weight)
open RHContourShortGrid (cutoff)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)}

private theorem at_input (q d b u e : PTm 1) (μ : PTm 2) (J H k L N t C E K κ m T p A W y : PTm 1)
    (src : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b)
    (pay : Γ ⊢[PRAAx] clocks q d J H k L b u e m p T A W N) :
    let g := fixed q d b u e
    let x := base (var 0 : PTm 1)
    let M := panels g (cutoff q b u) x
    let f := normalizer q
    let Pw := polynomial g N M x t C E K κ f (chartOrigin J)
    (Γ ⊢[PRAAx] weights g μ M x t C E K κ f W y) →
    (Γ ⊢[PRAAx] integrals q d b u e (var 0) J t C E K κ m T) →
    (Γ ⊢[PRAAx] vertices J b H Pw K C E κ f (regular q J k L) (twistedRoots q d J k) p) := by
  intro g x M f Pw rows parts
  unfold source at src
  ipra_rcases src as ⟨hq,hd,odd,cop⟩
  have h := RHContourQueryVertices.vertices (Γ := Γ) q d b u e μ (var 0) J H k L N t C E K κ m T p A W y
  simp only [RHContourQuerySeed.table,RHContourQuerySeed.rows,scalarAt_var] at h
  exact h hq hd odd cop hb pay rows parts

namespace Request

variable (r : Request)

def measured (μ : PTm 2) (W y : PTm 1) :=
  weights r.grid μ r.count x r.p r.w.C r.w.E r.K r.κ r.w.f W y

def parts (T : PTm 1) :=
  integrals modulus r.d r.b (succ r.m) r.clock (var 0) r.w.J r.p r.w.C r.w.E r.K r.κ r.m T

theorem selected (hN : Γ ⊢[PRAAx] le (num 100) r.N) :
    Γ ⊢[PRAAx] source modulus r.d := by
  have hT : Γ ⊢[PRAAx] le one r.frame.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid _ hN))
  exact (OrdinaryInvolutionSelection.guards r.frame hT).andE₁

theorem budget (W T : PTm 1) (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hc : Γ ⊢[PRAAx] le r.floor r.B) (hA : Γ ⊢[PRAAx] le (cost modulus r.d r.w.J) r.A)
    (hT : Γ ⊢[PRAAx] le T r.T) (hw : Γ ⊢[PRAAx] le W (weight r.C r.l)) :
    Γ ⊢[PRAAx] clocks modulus r.d r.w.J r.w.H r.plan.k r.plan.L r.b (succ r.m) r.clock r.m
      (seedPrecision r.w r.plan.B) T r.C W (degree r.w r.plan.B) := by
  have paid := RHContourQueryPrecision.paid (Γ := Γ) r.w.J r.w.H r.w.f r.A r.T (seedPrecision r.w r.plan.B)
  unfold clocks
  refine .andI r.stages ?_
  ipra_split!
  · exact le_refl _
  · exact le_trans (le_add_left _ _) (le_add_right _ _)
  · exact le_trans (mul_le_mul_right _ (add_le_add₂ hA hT)) paid
  · exact le_trans (le_add_right _ _) (le_add_right _ _)
  · exact r.degree_paid hN hc
  · exact hw

theorem from_parts (μ : PTm 2) (W y T : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N) (hc : Γ ⊢[PRAAx] le r.floor r.B)
    (hA : Γ ⊢[PRAAx] le (cost modulus r.d r.w.J) r.A) (hT : Γ ⊢[PRAAx] le T r.T)
    (hw : Γ ⊢[PRAAx] le W (weight r.C r.l))
    (rows : Γ ⊢[PRAAx] r.measured μ W y) (explicit : Γ ⊢[PRAAx] r.parts T) :
    Γ ⊢[PRAAx] comparisons r.rule r.N r.y :=
  r.vertices (at_input modulus r.d r.b (succ r.m) r.clock μ r.w.J r.w.H r.plan.k r.plan.L
    (degree r.w r.plan.B) r.p r.w.C r.w.E r.K r.κ r.m T (seedPrecision r.w r.plan.B) r.C W y
    (r.selected hN) (le_trans Common.one_le_two (RHContourQueryMesh.large r.w r.plan.B (r.height hN)))
    (r.budget W T hN hc hA hT hw) rows explicit)

end Request

#print axioms Request.selected
#print axioms Request.budget
#print axioms Request.from_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule

import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentMinor

/-! # Open-cell costs and the rank condition for the mixed estimate -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkConditions (tests)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkFilling (bessel)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra (matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure MomentEvidence (n : ℕ) where
  samples : MinorSamples n
  places : Frame.PlaceTable
  argument : PTm n
  main : PTm n
  error : PTm n

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

def placeBounds (s : MomentParameters n) (t : Frame.PlaceTable) (y : PTm n) :=
  le (ap2 (prodF t.count) s.f y) s.C ⋏
  Frame.degreeBound (ap2 (prodF t.degree) s.f y) (ap2 (prodF t.unit) s.f y)
    s.z s.v s.b s.w s.gap s.u s.k s.f s.ρ ⋏
  t.matchesAt y s.ρ s.k s.N s.b ⋏ t.inputs s.f y

def openCell (s : MomentParameters n) (e : MomentEvidence n) (r : PairRow n)
    (x : Cut n) (H Z : PTm n) :=
  let t := e.places
  let y := e.argument
  let a := s.atLevel r
  matEq (matAdd e.main e.error s.m s.m) Z s.m s.m ⋏
  le x.rank s.ρ ⋏ le x.term (pw s.b (num 270*pw (succ s.ρ) two*s.f)) ⋏
  s.placeBounds t y ⋏
  a.principal x H s.m e.main (succ s.ρ)
    (ap2 (prodF t.top) s.f y*t.measureNum y s.N s.k s.f s.ρ s.v s.g)
    (ap2 (prodF t.bottom) s.f y*t.measureDen y s.level s.k s.f s.ρ s.z s.a) ⋏
  a.error H s.m e.error s.b

theorem open_costs {r : PairRow n} {x : Cut n} {e : MomentEvidence n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw s.N s.f*x.minor) x.term)
    (data : Γ ⊢[PRAAx] s.openCell e r x H Z) :
    let a := s.atLevel r
    Γ ⊢[PRAAx] (neg (a.rank ≐ zero) ⟶ s.mixed a x H Z) ⋏ s.diagonal a x H Z := by
  intro a
  unfold ready clocks bounds at h
  ipra_rcases h as ⟨sh,ph,⟨arith,par,hk,_,hv,hz,pi,ha,clock,base⟩,
    budget,hc,hp,hl,count,_,_,price⟩
  unfold openCell placeBounds at data
  ipra_rcases data as ⟨sum,hj,cap,⟨coord,degree,read,inputs⟩,main,tail⟩
  have estimates := a.open_measure x e.places sh ph sum arith budget par hk hj cap hi large hp hl
    (.eqRefl _) hv hz pi ha clock base hc coord count degree read inputs main tail
  have hb := le_trans Common.one_le_two par.andE₁
  exact .andI (.impI (a.positive_rank_size x hb.wk Prf.hyp0 price.wk estimates.andE₁.wk))
    estimates.andE₂

#print axioms open_costs

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants

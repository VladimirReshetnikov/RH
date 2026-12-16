import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentCases
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentOpenSum

/-! # Obtain the common open-cell norm bound from place calculations -/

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

structure OpenCellData (n : ℕ) where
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

def openCell (s : MomentParameters n) (e : OpenCellData n) (r : PairRow n)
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

theorem openNorm_of_places {r : PairRow n} {x : Cut n} {e : OpenCellData n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (hi : Γ ⊢[PRAAx] le one x.index)
    (large : Γ ⊢[PRAAx] lt (pw s.N s.f*x.minor) x.term)
    (data : Γ ⊢[PRAAx] s.openCell e r x H Z) :
    Γ ⊢[PRAAx] s.openNorm x H Z := by
  have h' := h
  unfold ready clocks bounds at h
  ipra_rcases h as ⟨_,_,⟨arith,par,hk,_,hv,hz,pi,ha,clock,base⟩,
    _,_,_,_,count,_⟩
  unfold openCell placeBounds at data
  ipra_rcases data as ⟨sum,hj,cap,⟨coord,degree,read,inputs⟩,main,tail⟩
  have hn := le_trans Common.one_le_two arith.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have order := arith.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have hm := le_trans (pw_one_le (le_trans Common.one_le_two par.andE₁) _)
    par.andE₂.andE₂.andE₂.andE₁
  have den := e.places.measure_positive s.k s.ρ hm
    (le_congr (.eqRefl _) read.andE₂.andE₂.andE₁.eqSymm hn) hz ha inputs
  have facts := e.places.evaluate (le_trans Common.one_le_two par.andE₁) order hn
    par.andE₂.andE₂.andE₂.andE₂.andE₂ read inputs
  ipra_rcases facts as ⟨pos,deg,frame,places⟩
  have volume := e.places.measure s.N order hv pi clock base hm hj coord count degree
  exact openNorm_of_sum h' hi large sum (le_trans hj (by ipra_le!)) cap
    (Common.one_le_mul _ _ pos den) main tail
    (Frame.open_weights arith.andE₁.andE₁ par.andE₂.andE₁ hk deg frame places volume)

/-- The clearing equations of a pair entry already give the index
bounds required by both place comparisons. -/
theorem cleared_indices {r : PairRow n} (clear : Γ ⊢[PRAAx] r.cleared) :
    Γ ⊢[PRAAx] le one r.x.cut.index ⋏ le one r.y.cut.index := by
  unfold PairRow.cleared at clear
  ipra_rcases clear as ⟨ht,x,y⟩
  exact .andI (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) x ht))
    (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) y ht))

theorem normChecks_of_local {r : PairRow n} {x : Cut n} {e : OpenCellData n} {g : MinorSamples n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (hi : Γ ⊢[PRAAx] le one x.index)
    (big : Γ ⊢[PRAAx] lt (pw s.N s.f*x.minor) x.term ⟶ s.openCell e r x H Z)
    (small : Γ ⊢[PRAAx] le x.term (pw s.N s.f*x.minor) ⟶ s.minor g x H Z) :
    Γ ⊢[PRAAx] s.normChecks x H Z :=
  .andI (.impI (openNorm_of_places h.wk hi.wk Prf.hyp0 (big.wk.impE Prf.hyp0)))
    (.impI (minorNorm_of_samples r h.wk Prf.hyp0 (small.wk.impE Prf.hyp0)))

#print axioms openNorm_of_places
#print axioms normChecks_of_local

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants

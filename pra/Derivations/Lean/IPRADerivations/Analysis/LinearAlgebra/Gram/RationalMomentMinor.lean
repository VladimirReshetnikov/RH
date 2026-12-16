import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentChoice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMomentParameters

/-! # Both moment estimates from the minor quadratures -/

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

namespace MomentParameters

variable {s : MomentParameters n} {H Z A E : PTm n}

def minor (s : MomentParameters n) (g : MinorSamples n) (x : Cut n) (H Z : PTm n) :=
  le one x.minor ⋏ le one x.rank ⋏ g.estimates x H Z s.m s.level s.b s.k s.f s.C

def mixed (s : MomentParameters n) (r : PairRow n) (x : Cut n) (H Z : PTm n) :=
  r.mixedSize x H Z s.m s.P s.b s.cost s.identityAmount

def diagonal (s : MomentParameters n) (r : PairRow n) (x : Cut n) (H Z : PTm n) :=
  r.localSize x H Z s.m s.P s.L (pw s.b (r.k*r.f)) (s.cost*(s.R*(s.m*s.m)))

def minorNorm (s : MomentParameters n) (x : Cut n) (H Z : PTm n) :=
  RationalMatrixFamilies.PairData.sizeTest H Z s.m s.P
    (pw (pw s.level (two*x.rank*s.f)*x.maximum s.N s.f) s.k)
    (pw (pw s.b (s.k*s.f)) (num 4)) (pw s.b (s.k*s.f)) (s.cost*(s.P*s.C)*pw x.index s.k)

theorem minorNorm_of_samples (r : PairRow n) {x : Cut n} {g : MinorSamples n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (small : Γ ⊢[PRAAx] le x.term (pw s.N s.f*x.minor))
    (data : Γ ⊢[PRAAx] s.minor g x H Z) :
    Γ ⊢[PRAAx] s.minorNorm x H Z := by
  unfold ready clocks bounds at h
  ipra_rcases h as ⟨sh,ph,⟨arith,par,_,even,_⟩,_,_,hp,hl,count,dim,space,_⟩
  unfold minor MinorSamples.estimates at data
  ipra_rcases data as ⟨hx,hj,left,right,pos,he,iso,rows,eq,index,budget,direct,inverse⟩
  have hb := le_trans Common.one_le_two par.andE₁
  have hn := le_trans Common.one_le_two arith.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  let v := pw (pw s.b (s.k*s.f)) (num 4)
  have hv : Γ ⊢[PRAAx] le one v := pw_one_le (pw_one_le hb _) _
  have low : Γ ⊢[PRAAx] le v (pw s.b (num 4*(s.k*s.f))) := by
    unfold v
    ipra_pow_le
  exact (s.atLevel r).minor_mixture x g.samples sh ph left right pos he iso rows eq
    hp hn hx hv par hj even small index dim low budget direct inverse

theorem rates_of_minorNorm (r : PairRow n) {x : Cut n}
    (h : Γ ⊢[PRAAx] s.ready H)
    (estimate : Γ ⊢[PRAAx] s.minorNorm x H Z) :
    Γ ⊢[PRAAx] s.mixed (s.atLevel r) x H Z ⋏ s.diagonal (s.atLevel r) x H Z := by
  unfold ready clocks bounds at h
  ipra_rcases h as ⟨_,_,⟨_,par,_⟩,_,_,_,hl,count,_,space,_⟩
  have hb := le_trans Common.one_le_two par.andE₁
  have hm := le_trans (pw_le_pw_exp hb (by ipra_le! : Γ ⊢[PRAAx] le (num 5) (num 19)))
    par.andE₂.andE₂.andE₂.andE₁
  have hv : Γ ⊢[PRAAx] le one (pw (pw s.b (s.k*s.f)) (num 4)) := pw_one_le (pw_one_le hb _) _
  have paid := le_trans space (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hv))
  have plain := RationalMatrixFamilies.PairData.rescale_size hv (mul_le_mul_left _ count) estimate
  exact .andI ((s.atLevel r).low_rank_size x hb hm plain)
    (RationalMatrixFamilies.PairData.rescale_size hl paid plain)

#print axioms minorNorm_of_samples
#print axioms rates_of_minorNorm

end MomentParameters

end LeanProofs.IPRA.Analysis.PairedDiscriminants

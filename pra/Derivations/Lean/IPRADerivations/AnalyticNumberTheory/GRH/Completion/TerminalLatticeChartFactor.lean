import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartDivision

/-! Price every discarded quotient with the same scalar condition.
If c f is divisible by d w at the prime and w Q is integral, then
the signed error −c f Q is divisible by d. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnegative)
open GaussianRationalSyntheticDivision (qmul_congr)
open Primes (prime)
open RationalArithmetic (multiply_guard negative)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_negative denominator_valuation_zero)
open RationalGaussianEmbedding (embed embed_eq_iff embed_multiply embed_negative embed_congr negative_congr)
open RationalPrimeValuation (nonzero congr_value value_multiply)
open TerminalWeightedLocal (weighted)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "prod" => RationalArithmetic.multiply

theorem covered_factor (p d x u : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hu : Γ ⊢[PRAAx] integral p u)
    (h : Γ ⊢[PRAAx] embed (prod d u) ≐ embed x) :
    Γ ⊢[PRAAx] covered p d x := by
  unfold covered
  ipra_enter [hx] with [hp,hu,h]
  have a := congr_value p (prod d u) x hp hx ((embed_eq_iff _ _).iffMp h)
  have e := TerminalIndexedFactors.factors d u a.andE₁
  have b := value_multiply p d u hp e.andE₁ e.andE₂
  have ok : _ ⊢[PRAAx] zle (ZT.ofNat zero) (RationalPrimeValuation.value p u) :=
    le_congr ((zero_add _).eqTrans (denominator_valuation_zero p u hp hu)).eqSymm (.eqRefl _) (zero_le _)
  ipra_zle zsl ok with -ZT.toZ_eq a.andE₂ + ZT.toZ_eq b.andE₂

private theorem shuffle (d w a b : PTm n) :
    Γ ⊢[PRAAx] qmul d (qnegative (qmul a (qmul w b))) ≐
      qnegative (qmul (qmul (qmul d w) a) b) := by
  ipra_gauss_eq

theorem factor (p d w c f q x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] nonzero d) (hw : Γ ⊢[PRAAx] nonzero w)
    (ha : Γ ⊢[PRAAx] covered p (prod d w) (prod c f))
    (hb : Γ ⊢[PRAAx] weighted p w q)
    (e : Γ ⊢[PRAAx] embed x ≐ qnegative (qmul (embed (prod c f)) (embed q))) :
    Γ ⊢[PRAAx] covered p d x := by
  let a := divide (prod c f) (prod d w)
  have hn := (value_multiply p d w hp hd hw).andE₁
  have i := divide_integral p (prod d w) (prod c f) hp hn (multiply_guard _ _) ha
  refine covered_factor p d x (negative (prod a (prod w q))) hp
    (integral_negative _ _ hp (integral_multiply _ _ _ hp i hb)) ?_
  have t := (embed_negative (Γ := Γ) (prod a (prod w q))).eqTrans
    (negative_congr ((embed_multiply _ _).eqTrans (qmul_congr (.eqRefl _) (embed_multiply _ _))))
  have k := (qmul_congr (embed_multiply (Γ := Γ) d w).eqSymm (.eqRefl (embed a))).eqTrans
    ((embed_multiply _ _).eqSymm.eqTrans (embed_congr (cancel _ _ hn (multiply_guard _ _))))
  exact (embed_multiply _ _).eqTrans ((qmul_congr (.eqRefl _) t).eqTrans
    ((shuffle _ _ _ _).eqTrans ((negative_congr (qmul_congr k (.eqRefl _))).eqTrans e.eqSymm)))

#print axioms covered_factor
#print axioms factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

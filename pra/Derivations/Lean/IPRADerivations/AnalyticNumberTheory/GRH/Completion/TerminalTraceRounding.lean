import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceRecovery
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalGridRounding

/-! Recover a signed integer from a Gaussian trace estimate within
one quarter. The rounding box uses the observed numerator itself,
so no a priori height bound is required by this step. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRounding

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_scale zabs_tri zabs_neg)
open ComplexLogarithmRemainder (re im normSq eval_re_code)
open GaussianRationalGridRounding (coordinate error error_square box)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (distanceBounded bounded_difference_iff)
open RationalGaussianEmbedding (embed native embed_from_representation)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rounded (u : ZT n) (D : PTm n) := coordinate u.pos u.neg D (u.pos+u.neg) one
def nearest (z : PTm n) := rounded (re (rawGaussian z)) (rawDen z)

ipra_subst rounded
ipra_subst nearest

theorem half (u : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (two*zabs (error u.pos u.neg D (u.pos+u.neg) one)) D := by
  have b : Γ ⊢[PRAAx] box u.pos u.neg D (u.pos+u.neg) := by
    exact .andI (by ipra_le 𝔞 (u.pos+u.neg)*sl hD + 𝔞 u.pos*2)
      (by ipra_le 𝔞 (u.pos+u.neg)*sl hD + 𝔞 u.neg*2)
  apply Common.le_of_sq_le
  exact le_congr (by ipra_ring) (.eqRefl _) (error_square _ _ _ _ _ hD b)

private theorem gap (a b : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (num 4*(D*zabs (a-b))) (num 3*D)) :
    Γ ⊢[PRAAx] ZT.eq a b := by
  ipra_cases (lt_or_le zero (zabs (a-b))) as [pos,hz] with [hD,h]
  · apply lt_zero_absurd (i := zero) _
    ipra_le sl h + 𝔞 (num 4*D)*sl pos + sl hD
  · have e := le_antisymm hz (zero_le _)
    exact (le_antisymm (a := (a-b).pos) (b := (a-b).neg) (Common.add_eq_zero_left e)
      (Common.add_eq_zero_right e)).eqTrans (add_comm _ _)

theorem exact_integer (u a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (num 4*zabs (u-ZT.ofNat D*a)) D) :
    Γ ⊢[PRAAx] ZT.eq (rounded u D) a := by
  let e := error u.pos u.neg D (u.pos+u.neg) one
  have ht : Γ ⊢[PRAAx] le (D*zabs (rounded u D-a)) (zabs (u-ZT.ofNat D*a)+zabs e) := by
    refine le_congr (zabs_scale D (rounded u D-a)) (congrAdd (.eqRefl _) (zabs_neg e)) (zabs_tri ?_)
    simp only [e,error,rounded,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_neg,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    ring
  have he := half u D hD
  apply gap _ _ D hD
  ipra_le 4*sl ht + sl h + 2*sl he

theorem quarter (z : PTm n) (a : ZT n)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed (normalize a one)) one (num 4)) :
    Γ ⊢[PRAAx] ZT.eq (nearest z) a := by
  let D := rawDen z
  let y := rawGaussian z
  let u := native (ZT.ofNat D*a)
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  have ha : Γ ⊢[PRAAx] RationalArithmetic.represents (normalize a one) (ZT.ofNat D*a) D := by
    ipra_lc [RationalArithmetic.represents] 𝔞 D * ZT.toZ_eq (normalize_preserves_value (Γ := Γ) a one (le_refl one))
  have bound := (bounded_difference_iff z (embed (normalize a one)) y u D one (num 4)
    hD (by ipra_pos) (raw_represents z) (embed_from_representation _ _ _ ha)).iffMp h
  have coord : Γ ⊢[PRAAx] zabs (re (GaussianRootAlgebra.sub y u)) ≐ zabs (re y-ZT.ofNat D*a) := by
    apply Foundations.GapDecision.zabs_congr
    simp only [u,native,GaussianRootAlgebra.re_sub,eval_re_code,ZT.toZ_sub]
  apply exact_integer (re y) a D hD
  apply Common.le_of_sq_le
  refine le_congr (congrMul (congrMul (.eqRefl _) coord) (congrMul (.eqRefl _) coord)) (.eqRefl _) ?_
  have hi := zero_le (Γ := Γ) (zabs (im (GaussianRootAlgebra.sub y u))*zabs (im (GaussianRootAlgebra.sub y u)))
  change _ ⊢[PRAAx] le ((num 4*num 4) * (zabs (re (GaussianRootAlgebra.sub y u))*
    zabs (re (GaussianRootAlgebra.sub y u)) + zabs (im (GaussianRootAlgebra.sub y u))*
    zabs (im (GaussianRootAlgebra.sub y u)))) _ at bound
  ipra_le sl bound + 16*sl hi

#print axioms quarter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRounding

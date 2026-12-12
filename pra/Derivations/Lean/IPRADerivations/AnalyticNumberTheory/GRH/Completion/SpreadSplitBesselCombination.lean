import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReadback

/-! Propagate a uniform error through the coefficient pairing
used in the Gram residual. Each of G terms costs at most K/D
when its coefficient has norm at most K. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalConjugation (point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadClassPairing (combination combination_at entries)
open SpreadGramError (mixed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def capped (X : PTm 2) (G K x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    bounded (inst2 X (var 0) (Syn.shift x)) (Syn.shift K) one)

def near (T V : PTm 2) (G D y z i j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    distanceBounded (cell (inst2 T (var 0) (Syn.shift y)) (Syn.shift i) (Syn.shift j))
      (cell (inst2 V (var 0) (Syn.shift z)) (Syn.shift i) (Syn.shift j)) one (Syn.shift D))

ipra_subst capped [subst_bounded,Syn.subst_shift,Syn.shift_subst]
ipra_subst near [subst_distanceBounded,Syn.subst_shift,Syn.shift_subst]

theorem paired_error (X T V : PTm 2) (G d K D x y z i j : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (bound : Γ ⊢[PRAAx] capped X G K x) (err : Γ ⊢[PRAAx] near T V G D y z i j) :
    Γ ⊢[PRAAx] distanceBounded (cell (combination X T G d x y) i j)
      (cell (combination X V G d x z) i j) (G*K) D := by
  refine distance_congr (combination_at X T _ _ _ _ _ _ hi hj).eqSymm
    (combination_at X V _ _ _ _ _ _ hi hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold SpreadGramError.inner
  ipra_qsum_dist K D [hg] with [hd]
  have a := point_bound _ _ _ (le_refl _) (bound.allOpen.wk.impE hg)
  have b := err.allOpen.wk.impE hg
  ipra_rw [mixed_at X (entries T),mixed_at X (entries V),SpreadClassPairing.entry_at T,
    SpreadClassPairing.entry_at V] using [subst_distanceBounded,GaussianRationalHorner.subst_qmul]
  exact distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right _) (.eqRefl _)
    (distance_mul_left_one hd a b)

#print axioms paired_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

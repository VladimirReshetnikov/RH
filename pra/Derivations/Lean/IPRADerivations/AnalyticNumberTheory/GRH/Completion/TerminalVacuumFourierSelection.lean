import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.Polynomials.RootFinding.DominantTerms.DirectionSelection.GaussianDominantPairAlgebra
import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.OrderTactics

/-! The finite Fourier normalization selects the first sufficiently
large product of an inversion coefficient with the corresponding
vacuum sample. Its margin follows from the original positive value of
the complete sum and allows rational samples at a finite observation. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierSelection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents radius_numerator_norm)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (bounded distanceBounded check checker_reflection checker_boolean bounded_to_cleared)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (x M D : PTm n) := pairT x (pairT M D)
def testBody (f : PTm 2) : PTm 2 :=
  check (inst2 f (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

def chosen (f : PTm 2) (N x M : PTm n) := Search.mu (testBody f) N (data x M (two*N))

theorem test_at (f : PTm 2) (i x M D : PTm n) :
    Γ ⊢[PRAAx] inst2 (testBody f) i (data x M D) ≐ check (inst2 f i x) M D := by
  change Γ ⊢[PRAAx] Syn.subst ![i,data x M D] (testBody f) ≐ check (inst2 f i x) M D
  simp only [testBody,check,subst_ap3,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp3 _ (congrInst2 f (.eqRefl i) (fst_pair _ _))
    ((congrFst (snd_pair x (pairT M D))).eqTrans (fst_pair M D))
    ((congrSnd (snd_pair x (pairT M D))).eqTrans (snd_pair M D))

private theorem small_sum_impossible (f : PTm 2) (N x M : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (close : Γ ⊢[PRAAx] distanceBounded (radiusPoint M one) (sum f N x) M (num 4))
    (small : Γ ⊢[PRAAx] summandsBounded f N x M (two*N)) : Γ ⊢[PRAAx] Fm.bot := by
  have hD : Γ ⊢[PRAAx] le one (two*N) := Common.one_le_mul _ _ (le_succ_self one) hN
  have h₄ : Γ ⊢[PRAAx] le one (num 4) := by ipra_le!
  have added := uniform_sum_bound f N x M (two*N) hD small
  have half : Γ ⊢[PRAAx] bounded (sum f N x) (two*M) (num 4) :=
    bounded_radius_mono _ _ _ _ _ hD h₄ (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) added
  have bound := norm_from_distance_same h₄ close half
  have raw := bounded_to_cleared _ _ one _ _ (le_refl one) h₄
    (radius_represents M one (le_refl one)) bound
  have squares : Γ ⊢[PRAAx] le ((num 4*M)*(num 4*M)) ((num 3*M)*(num 3*M)) :=
    le_congr ((congrMul (.eqRefl _) (radius_numerator_norm M)).eqTrans (by ipra_ring)) (by ipra_ring) raw
  have natural := Common.le_of_sq_le squares
  have cmp : Γ ⊢[PRAAx] le (num 4) (num 3) :=
    Common.mul_cancel_le hM (le_congr (mul_comm _ _) (mul_comm _ _) natural)
  exact le_lt_absurd _ cmp (le_refl _)

/-- A Fourier inversion sum observed within one quarter of its positive
reference has a computed row of modulus greater than M/(2N). -/
theorem selected (f : PTm 2) (N x M : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M)
    (close : Γ ⊢[PRAAx] distanceBounded (radiusPoint M one) (sum f N x) M (num 4)) :
    let i := chosen f N x M
    Γ ⊢[PRAAx] lt i N ⋏ neg (bounded (inst2 f i x) M (two*N)) := by
  intro i
  let y := data x M (two*N)
  have spec := Search.search_spec (f := testBody f) (Γ := Γ) N i y
  have inside : Γ ⊢[PRAAx] lt i N := by
    refine .orE (lt_or_eq_of_le spec.andE₁) Prf.hyp0 ?_
    have stop : (i ≐ N) :: Γ ⊢[PRAAx] i ≐ N := Prf.hyp0
    apply Prf.botE
    apply small_sum_impossible f N x M hN.wk hM.wk close.wk
    unfold summandsBounded
    ipra_enter [index] with [stop] using [i,chosen,y,data,two]
    let k : PTm (n+1) := var 0
    let S (u : PTm n) := Syn.shift u
    let w := data (S x) (S M) (two*S N)
    have before : _ ⊢[PRAAx] lt k (Search.mu (testBody f) (S N) w) :=
      lt_congr (.eqRefl _) stop.eqSymm index
    have none := Search.search_minimal (f := testBody f) before
    let Δ := lt k (S N) :: (Search.mu (testBody f) (S N) w ≐ S N) :: Γ.map Fm.shift
    have read := test_at (Γ := Δ) f k (S x) (S M) (two*S N)
    have valid : Δ ⊢[PRAAx] check (inst2 f k (S x)) (S M) (two*S N) ≐ one := by
      refine .orE (checker_boolean _ _ _) ?_ Prf.hyp0
      exact .botE _ (.impE none.wk (read.wk.eqTrans Prf.hyp0))
    exact (checker_reflection _ _ _).iffMp valid
  have output := Prf.impE spec.andE₂.andE₁ inside
  have value : Γ ⊢[PRAAx] check (inst2 f i x) M (two*N) ≐ zero :=
    (test_at f i x M (two*N)).eqSymm.eqTrans output
  refine .andI inside (.impI ?_)
  let Δ := bounded (inst2 f i x) M (two*N) :: Γ
  have pos : Δ ⊢[PRAAx] check (inst2 f i x) M (two*N) ≐ one :=
    (checker_reflection _ _ _).iffMpr Prf.hyp0
  exact succ_ne_zero (a := PTm.zero) (pos.eqSymm.eqTrans value.wk)

#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumFourierSelection

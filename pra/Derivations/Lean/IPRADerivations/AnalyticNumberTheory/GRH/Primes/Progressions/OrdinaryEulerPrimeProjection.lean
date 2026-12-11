import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerRealWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogCell
import IPRADerivations.Analysis.Euler.VerticalBounds.Projections.GaussianEulerVerticalProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! The real projection used in the linear Euler sum commutes with
the original Gaussian finite fold. The literal prime weights have a
uniform unit bound for character orthogonality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerPrimeProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (qnegative subst_qnegative bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_right)
open GaussianCoefficientNameBounds (bounded_radius_mono_same bounded_radius_mono_den)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open CountedDiskMercatorLogCell (realTwice subst_realTwice real_twice_add)
open ComplexQuarticVariation (weight subst_weight)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativeRealTwice (z : PTm n) := realTwice (qnegative z)
ipra_subst negativeRealTwice [subst_realTwice, subst_qnegative]

theorem project_congr {z w : PTm n} (h : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] negativeRealTwice z ≐ negativeRealTwice w := by
  ipra_congr (negativeRealTwice (var 0) : PTm 1) with [h] using [subst_negativeRealTwice]

theorem project_zero : Γ ⊢[PRAAx] negativeRealTwice (qzero : PTm n) ≐ qzero := by
  have neg := (negative_as_minusOne (Γ := Γ) (qzero : PTm n)).eqTrans (qmul_zero_right _)
  have pr : Γ ⊢[PRAAx] realTwice (qzero : PTm n) ≐ qzero :=
    (qmul_congr (.eqRefl _) GaussianEulerVerticalProjection.projection_zero).eqTrans (qmul_zero_right _)
  exact (qmul_congr (.eqRefl _) (RationalGaussianRealPart.embed_congr (congrFst neg))).eqTrans pr

theorem project_add (z w : PTm n) :
    Γ ⊢[PRAAx] negativeRealTwice (qadd z w) ≐ qadd (negativeRealTwice z) (negativeRealTwice w) := by
  have neg := (negative_as_minusOne (Γ := Γ) (qadd z w)).eqTrans
    ((GaussianRationalCoefficientScaling.qmul_add minusOne z w).eqTrans
      (qadd_congr (negative_as_minusOne z).eqSymm (negative_as_minusOne w).eqSymm))
  exact (qmul_congr (.eqRefl _) (RationalGaussianRealPart.embed_congr (congrFst neg))).eqTrans
    (real_twice_add (qnegative z) (qnegative w))

def projectBody (f : PTm 2) : PTm 2 := negativeRealTwice f

theorem project_at (f : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectBody f) i x ≐ negativeRealTwice (inst2 f i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,x] (negativeRealTwice f) ≐ negativeRealTwice (inst2 f i x)
  rw [subst_negativeRealTwice]
  exact .eqRefl _

private def foldLaw (f : PTm 2) (i x : PTm n) : Fm PTm n :=
  sum (projectBody f) i x ≐ negativeRealTwice (sum f i x)

ipra_subst foldLaw

private theorem fold_zero (f : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] foldLaw f zero x :=
  (GaussianRationalFiniteSum.sum_zero _ _).eqTrans
    (project_zero.eqSymm.eqTrans (project_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm))

private theorem fold_succ (f : PTm 2) (i x : PTm n) (h : Γ ⊢[PRAAx] foldLaw f i x) :
    Γ ⊢[PRAAx] foldLaw f (succ i) x :=
  (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    ((qadd_congr h (project_at f i x)).eqTrans
      ((project_add _ _).eqSymm.eqTrans (project_congr (GaussianRationalFiniteSum.sum_succ f i x).eqSymm)))

theorem sum_project (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] sum (projectBody f) N x ≐ negativeRealTwice (sum f N x) := by
  have all : Γ ⊢[PRAAx] .all (foldLaw f (var 0) (Syn.shift x)) := by
    ipra_qfind (trivial) [subst_foldLaw]
    · exact fold_zero f x
    · exact fold_succ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] foldLaw f N x
  simpa only [subst_foldLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE N

def primeWeight (K a b N : PTm n) := sel (isP N) (weight K a b N) qzero
ipra_subst primeWeight [sel, FactorVector.subst_isP, subst_weight]

def primeWeightData (K a b : PTm n) := pairT K (pairT a b)
ipra_subst primeWeightData

def primeWeightBody : PTm 2 :=
  primeWeight (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (succ (var 0))

theorem prime_weight_at (K a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 primeWeightBody i (primeWeightData K a b) ≐ primeWeight K a b (succ i) := by
  have head : Γ ⊢[PRAAx] fstT (primeWeightData K a b) ≐ K := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT (primeWeightData K a b) ≐ pairT a b := snd_pair _ _
  simp only [primeWeightBody, inst2, subst_primeWeight, subst_fstT, subst_sndT, PTm.subst_succ,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (primeWeight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [head, (congrFst tail).eqTrans (fst_pair _ _), (congrSnd tail).eqTrans (snd_pair _ _),
      Prf.eqRefl (succ i)] using [subst_primeWeight]

theorem prime_weight_cap (K a b N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] bounded (primeWeight K a b N) one one := by
  ipra_rcases (isP_01 N) as off | on with [hN, hb, ha]
  · exact bound_congr (sel_zero off).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianCoefficientNameBounds.bounded_radius_mono_one (zero_le one) MetricTactics.bounded_qzero)
  · exact bound_congr (sel_one on).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_den (le_refl one) hN (OrdinaryEulerRealWeight.weight_reciprocal_bound K a b N hN hb ha))

#print axioms sum_project
#print axioms prime_weight_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryEulerPrimeProjection

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAverageTransport

/-! # The product average is stable under retained translations -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (factorRank factorModulus factor_lt factor_transport conjugation permutes_conjugation
  subst_factorRank)
open GaussianMatrixEnergy (stableTranslations retainedConjugates rightRange_stable)
open GaussianRationalPermutationSum (range_at)
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalProjectedEnergy.Regular (conjugateAt subst_conjugateAt)
open SpreadDualVolume (dimension subst_dimension)
open SpreadSingular (field subst_field factor_field)
open Rows (keep params subst_params)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p r k f g i W s : PTm n}

theorem axisValue_transport (side : Bool)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f))
    (hi : Γ ⊢[PRAAx] lt i (Simultaneous.total q p (dimension r k) f))
    (a : Γ ⊢[PRAAx] neg (inst2 keep (factorRank side q p (dimension r k) f g)
      (params (factorModulus side q p) r k f) ≐ zero)) :
    let j := inst2 conjugation i (pairT g (Simultaneous.args q p (dimension r k) f))
    Γ ⊢[PRAAx] axisValue side true q p r k f zero j ≐ axisValue side true q p r k f zero i := by
  have hj := range_at _ _ _ _ (permutes_conjugation hq.andE₁ hp.andE₁ hg).andE₁ hi
  have tr := factor_transport side hq.andE₁ hp.andE₁ hg hi
  have v := rationalAt_transport (factor_field side hq hp) hk (.andI (factor_lt side hq.andE₁ hp.andE₁ hg) a)
    (factor_lt side hq.andE₁ hp.andE₁ hi) (factor_lt side hq.andE₁ hp.andE₁ hj) tr
  exact congrFst v

theorem averageCoeff_conjugate
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p (dimension r k) f))
    (a : Γ ⊢[PRAAx] neg (inst2 keep (factorRank false q p (dimension r k) f g) (params q r k f) ≐ zero))
    (b : Γ ⊢[PRAAx] neg (inst2 keep (factorRank true q p (dimension r k) f g) (params p r k f) ≐ zero)) :
    Γ ⊢[PRAAx] conjugateAt averageCoeff (Simultaneous.total q p (dimension r k) f)
      (Simultaneous.args q p (dimension r k) f) (averageData q p r k f) g := by
  unfold conjugateAt
  ipra_enter [hi] with [hq,hp,hk,hg,a,b] using [subst_dimension,subst_field,subst_averageData,
    Simultaneous.subst_total,Simultaneous.subst_args,subst_inst2,subst_factorRank,subst_params,subst_rationalEq]
  have l := axisValue_transport false hq hp hk hg hi a
  have r := axisValue_transport true hq hp hk hg hi b
  exact rationalEq_of_eq ((averageCoeff_at _ _ _ _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_congr l r)).eqTrans (averageCoeff_at _ _ _ _ _ _).eqSymm))

theorem average_invariant (f : PTm n)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] retainedConjugates keep averageCoeff q p (dimension r k) f
      (averageData q p r k f) (params q r k f) (params p r k f) := by
  unfold retainedConjugates
  ipra_enter [hg,a,b] with [hq,hp,hk] using [subst_dimension,subst_field,subst_averageData,
    Simultaneous.subst_total,Simultaneous.subst_args,subst_inst2,subst_factorRank,subst_params,subst_conjugateAt]
  exact averageCoeff_conjugate hq hp hk hg a b

theorem stable_of_average
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] averageRange W s q p r k f) :
    Γ ⊢[PRAAx] stableTranslations keep W s q p (dimension r k) f (params q r k f) (params p r k f) :=
  rightRange_stable hq.andE₁ hp.andE₁ h (average_invariant f hq hp hk)

#print axioms axisValue_transport
#print axioms average_invariant
#print axioms stable_of_average

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairExpanded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairSchedule

/-! The two equal length blocks of the scalar library are exchanged
by an explicit address map. This works inside the arithmetic
without a choice of witnesses for the individual entries. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open RationalArithmetic (select select_zero select_one)
open TerminalGeneratorReadback (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def mate (L j : PTm n) :=
  select (Signum.sg (monus (length L) j)) (monus j (length L)) (length L+j)

ipra_subst mate

variable (F C L A m N u i R : PTm n)

theorem to_pool (j k P Q : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j (length A)) (hk : Γ ⊢[PRAAx] lt k (length A))
    (ej : Γ ⊢[PRAAx] entry A j ≐ P) (ek : Γ ⊢[PRAAx] entry A k ≐ Q) :
    let z := root F m u i
    let W := pool F m (library A m N) u
    (Γ ⊢[PRAAx] distanceBounded (point (value Q m z)) (value P m z) one R) →
    (Γ ⊢[PRAAx] lt k (succ (fstT W)) ⋏
      distanceBounded (point (evaluation W m i k)) (evaluation W m i j) one R) := by
  intro z W e
  exact .andI (in_pool _ _ _ _ _ _ hk) (distance_congr
    (point_congr (library_read _ _ _ _ _ _ _ _ hi hk ek).eqSymm)
    (library_read _ _ _ _ _ _ _ _ hi hj ej).eqSymm (.eqRefl _) (.eqRefl _) e)

theorem address (j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (budget F C L m R) u)
    (hc : Γ ⊢[PRAAx] conjugates F C m u i (budget F C L m R))
    (ha : Γ ⊢[PRAAx] A ≐ expanded F C L m) (hj : Γ ⊢[PRAAx] lt j (length A)) :
    let W := pool F m (library A m N) u
    Γ ⊢[PRAAx] lt (mate L j) (succ (fstT W)) ⋏
      distanceBounded (point (evaluation W m i (mate L j))) (evaluation W m i j) one R := by
  intro W
  have sz := (congrFst ha).eqTrans (expanded_size F C L m)
  ipra_cases (lt_or_le j (length L)) as [first,last] with [hi,rank,hR,hu,hc,ha,hj,sz]
  · have e : _ ⊢[PRAAx] mate L j ≐ length L + j :=
      select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ first))
    have hk := lt_congr e.eqSymm sz.eqSymm (by ipra_le sl first :
      _ ⊢[PRAAx] lt (length L+j) (length L+length L))
    exact to_pool F A m N u i R j (mate L j) _ _ hi hj hk
      ((entry_congr ha (.eqRefl _)).eqTrans (expanded_first _ _ _ _ _ first))
      ((entry_congr ha e).eqTrans (expanded_second _ _ _ _ _ first))
      (at_entry _ _ _ _ _ _ _ _ hi rank hR hu hc first).andE₁
  · have e : _ ⊢[PRAAx] mate L j ≐ monus j (length L) :=
      select_zero _ _ _ ((Common.congrSg last).eqTrans Signum.sg_zero)
    have small := offset L j last (lt_congr (.eqRefl _) sz hj)
    have hk := lt_congr e.eqSymm sz.eqSymm (lt_of_lt_of_le small (le_add_right _ _))
    exact to_pool F A m N u i R j (mate L j) _ _ hi hj hk
      ((entry_congr ha (eq_add_of_le last)).eqTrans (expanded_second _ _ _ _ _ small))
      ((entry_congr ha e).eqTrans (expanded_first _ _ _ _ _ small))
      (at_entry _ _ _ _ _ _ _ _ hi rank hR hu hc small).andE₂

#print axioms to_pool
#print axioms address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

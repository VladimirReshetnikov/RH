import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEvaluationPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceSplitPrime

/-! # A closed split-prime theorem for the ordinary order

For every level and every bound, a single prime above the bound
admits normalized evaluation rows at all precisions. Only the row
witness is chosen under the precision quantifier. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalMetricGraph (subst_simpleTensor subst_tensorBasis)
open RationalSplitColumn (admitsRow_of subst_admitsRow splitAtEveryPrecision
  hasSplitPrime hasSplitPrime_of)
open RationalStarAlgebraTraceForm (subst_stdCol)
open SpreadNeighborTraceReduction (level level_at level_guards)
open SpreadNeighborSplitChart (progression prime_at_level)
open SpreadNeighborOrdinaryConductor (conductor subst_conductor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q a b : PTm n}

theorem tables_all_precisions (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le one q) (period : Γ ⊢[PRAAx] conductor (succ a) b ≐ q)
    (split : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let A := tables a b
    Γ ⊢[PRAAx] splitAtEveryPrecision p A.E A.a A.dim := by
  dsimp only [splitAtEveryPrecision]
  ipra_enter [] with [hp,hq,period,split] using [subst_prime,subst_admitsRow,subst_conductor,
    rem,progression,PTm.subst_num,tables,tail3,tail5,tail7,tail11,quadratic,RationalQuadratic.tables,
    RationalMetricGraph.TraceOrder.tensor,RationalMetricGraph.TraceOrder.binary,
    RationalMetricGraph.TraceOrder.cyclotomic,subst_simpleTensor,subst_tensorBasis,
    RationalNegacyclic.subst_basis,RationalCyclotomic.subst_basis,RationalQuadratic.subst_basis,
    subst_stdCol,pw,subst_ap2]
  obtain ⟨_,row⟩ := tables_at_precision _ _ (var 0) hp hq period split
  exact admitsRow_of row

theorem level_has_split_prime (x F : PTm n) :
    let A := levelTables x
    Γ ⊢[PRAAx] hasSplitPrime A.E A.a A.dim F := by
  have h := prime_at_level (Γ := Γ) (var 0) x F
  have guard := (level_guards (Γ := Γ) (var 0) x).andE₁
  have eq : Γ ⊢[PRAAx] conductor (succ (binaryIndex x)) (ternaryIndex x) ≐
      inst1 (level (var 0)) x := by
    rw [level_at]
    exact level_conductor x
  exact hasSplitPrime_of h.andE₁ h.andE₂.andE₂
    (tables_all_precisions h.andE₁ guard eq h.andE₂.andE₁)

theorem level_has_split_prime_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
    (let A := levelTables (var 1)
     hasSplitPrime A.E A.a A.dim (var 0)) :=
  closeUniv 2 (level_has_split_prime _ _)

#print axioms tables_all_precisions
#print axioms level_has_split_prime
#print axioms level_has_split_prime_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

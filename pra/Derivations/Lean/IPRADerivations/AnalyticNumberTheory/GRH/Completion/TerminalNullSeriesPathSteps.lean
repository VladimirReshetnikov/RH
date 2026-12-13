import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSpot

/-! Read all degree jumps of an inner power from its path word. The
terminal degree is supplied separately and does not need to be a digit. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (multiply subst_multiply select subst_select select_zero select_one)
open RationalAlgebra (multiply_congr)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open Totatives (sg_lt sg_le)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def routeEnd (R w K k i : PTm n) :=
  select (eqb i K) (digit R w i) k
ipra_subst routeEnd

def routeDegree (R w K k j : PTm n) :=
  monus (routeEnd R w K k (succ j)) (digit R w j)
ipra_subst routeDegree

theorem route_end_before (R w K k i : PTm n) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] routeEnd R w K k i ≐ digit R w i :=
  select_zero _ _ _ (eqb_of_ne (Common.ne_of_lt hi))

theorem route_end_last (R w K k : PTm n) :
    Γ ⊢[PRAAx] routeEnd R w K k K ≐ k :=
  select_one _ _ _ (eqb_of_eq (.eqRefl _))

def routeBody : PTm 2 :=
  let x := var 1
  let a := fstT x
  let b := sndT x
  entry (fstT a) (routeDegree (fstT (sndT a)) (sndT (sndT a)) (fstT b) (sndT b) (var 0))

def routeProduct (A R w K k i : PTm n) :=
  RationalScalarDeterminantGaussianEmbedding.product routeBody i (pairT (pairT A (pairT R w)) (pairT K k))
ipra_subst routeProduct [RationalScalarDeterminantGaussianEmbedding.subst_product]

theorem route_body_at (A R w K k j : PTm n) :
    Γ ⊢[PRAAx] inst2 routeBody j (pairT (pairT A (pairT R w)) (pairT K k)) ≐
      entry A (routeDegree R w K k j) := by
  ipra_eval [routeBody,subst_entry,subst_routeDegree]

theorem route_product_next (A R w K k i : PTm n) :
    Γ ⊢[PRAAx] routeProduct A R w K k (succ i) ≐
      multiply (routeProduct A R w K k i) (entry A (routeDegree R w K k i)) :=
  (product_succ _ _ _).eqTrans (multiply_congr (.eqRefl _) (route_body_at _ _ _ _ _ _))

#print axioms route_end_before
#print axioms route_end_last
#print axioms route_body_at
#print axioms route_product_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

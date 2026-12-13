import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationPair

/-! The coordinate of the unscaled source vector agrees with the full grid contraction. No division by the interpolation denominators is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (family words width active)
open GaussianRationalHorner (qzero qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFubini (rowSumBody row_sum_at)
open HeckeColengthResidueSums (coordinateBody coordinate_body_at)
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalFubini (columnFirst rowFirst fubini)
open HeckeColengthResidueSums (weightedVector weighted_vector_at)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def unscaled (P b T d J z : PTm 1) :=
  weightedVector (rows a P T d J z) (VectorJet.samples a (succ P) b)
    (pw a.p (succ P)) a.degree a.fullWords (var 0)

def expanded (P b l T d z : PTm 1) :=
  contraction (matrix a T d z) a.records a.Q (MinorLift.transform a (succ P) b l)
    a.degree (succ (MinorLift.horizon a))

theorem coordinate_agrees (g : Generated M x) (P b l T d J z : PTm 1)
    (hp : prime a.p ∈ theory M x) (hl : lt l a.degree ∈ theory M x)
    (h : setup T a.records a.Q ∈ theory M x) (ok : MinorSite.valid a.records a.Q ∈ theory M x)
    (wide : le (extent a T d) J ∈ theory M x) :
    qAgrees a.p (succ P) (visibleNat (entry (unscaled a P b T d J z) l))
      (expanded a P b l T d z) ∈ theory M x := by
  let A := productBody a P b T d J z
  let B := rowSumBody grid
  let p := pairT (var 0 : PTm 1) l
  let q := pairT (nodes a) (axis a P b l T d z)
  have nil : Uses (theory M x) [] := by simp [Uses]
  have ctx := prepend hp (prepend hl (prepend h (prepend ok (prepend wide nil))))
  have terms : Fm.all (lt (var 0) (Syn.shift a.fullWords) ⟶
      qAgrees (Syn.shift a.p) (Syn.shift (succ P)) (inst2 A (var 0) (Syn.shift p))
        (inst2 B (var 0) (Syn.shift q))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_qAgrees,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    intro v hv
    change lt v a.fullWords ∈ theory M x at hv
    change qAgrees a.p (succ P) (inst2 A v p) (inst2 B v q) ∈ theory M x
    have u := prepend hv ctx
    exact close (maximal M x) u (word_agrees a P b l T d J z v (item u 1) (item u 2)
      (item u 3) (item u 4) (item u 0) (item u 5))
  have use := prepend terms ctx
  apply close (maximal M x) use
  have first := weighted_vector_at (rows a P T d J z) (VectorJet.samples a (succ P) b)
    (pw a.p (succ P)) a.degree a.fullWords (var 0) l (item use 2)
  refine q_agree_trans (item use 1) (visible_remainder _ _ _ _ (item use 1) first) ?_
  refine q_agree_congr (visible_sum _ _ _).eqSymm
    (GaussianRationalFubini.fubini grid a.fullWords (nodes a) (axis a P b l T d z)) ?_
  exact q_agree_sum A B a.p (succ P) a.fullWords p q (item use 1) (item use 0)

#print axioms coordinate_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

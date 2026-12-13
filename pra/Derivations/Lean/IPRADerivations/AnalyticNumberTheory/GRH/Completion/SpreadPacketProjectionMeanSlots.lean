import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMeanInstances

/-! Price the omitted slots from row estimates in each class. No hypothesis on norms of retained rows is used. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadGramError (sub_congr)
open SpreadMatrixTrace (diagonal diagonal_at)
open SpreadMatrixCompression (rowGram)
open TerminalContext (Consistent Uses close)

variable {n : ℕ} {Ω : Set (Fm PTm n)}

theorem reprice {x y u : PTm n} (max : Maximal Consistent Ω)
    (e : [positive (qsub u y)] ⊢[PRAAx] x ≐ y)
    (a : positive (qsub u y) ∈ Ω) : positive (qsub u x) ∈ Ω :=
  close max (Γ := [positive (qsub u y)]) (by simp [Uses,a])
    (positive_congr (sub_congr (.eqRefl _) e.eqSymm) Prf.hyp0)

theorem omitted_class (D K R c u : PTm n) (max : Maximal Consistent Ω)
    (a : ∀ j : PTm n, lt j (monus K D) ∈ Ω →
      positive (qsub u (cell R (K*c+(D+j)) (K*c+(D+j)))) ∈ Ω) :
    positive (qsub (qmul (naturalPoint (monus K D)) u)
      (inst2 tailBody c (tailData D K R))) ∈ Ω := by
  refine reprice max (tail_at _ _ _ _) (uniform_mem _ _ _ _ max ?_)
  intro j hj
  refine reprice max ?_ (a j hj)
  refine (offset_at _ _ _ _).eqTrans ((offset_at _ _ _ _).eqTrans ?_)
  rw [diagonal_at]
  exact .eqRefl _

theorem omitted_rows (Z D K C d u : PTm n) (max : Maximal Consistent Ω)
    (a : ∀ c j : PTm n, lt c C ∈ Ω → lt j (monus K D) ∈ Ω →
      positive (qsub u (cell (rowGram Z (K*C) d) (K*c+(D+j)) (K*c+(D+j)))) ∈ Ω) :
    positive (qsub (qmul (naturalPoint C) (qmul (naturalPoint (monus K D)) u))
      (tailEnergy Z D K C d)) ∈ Ω :=
  uniform_mem _ _ _ _ max (fun c hc => omitted_class D K _ c u max (fun j hj => a c j hc hj))

theorem charge {x y z : PTm n} (max : Maximal Consistent Ω)
    (a : positive (qsub x y) ∈ Ω) (b : positive (qsub y z) ∈ Ω) :
    positive (qsub x z) ∈ Ω :=
  close max (Γ := [positive (qsub x y),positive (qsub y z)]) (by simp [Uses,a,b])
    (price_trans Prf.hyp0 Prf.hyp1)

#print axioms reprice
#print axioms omitted_class
#print axioms omitted_rows
#print axioms charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

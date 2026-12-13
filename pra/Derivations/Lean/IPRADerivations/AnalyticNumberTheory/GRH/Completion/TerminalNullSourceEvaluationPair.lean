import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationRow

/-! Compare each embedded term of the natural source sum with its Gaussian interpolation row. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def rows (P T d J z : PTm 1) :=
  sourceRows (fillings T a.records a.Q) a.p (succ P) (width a.records a.Q) d J z

def matrix (T d z : PTm 1) := active T a.records a.Q (succ d) (visibleNat z)

def axis (P b l T d z : PTm 1) :=
  parameters (matrix a T d z) a.records a.Q (MinorLift.transform a (succ P) b l)
    a.degree (succ (MinorLift.horizon a))

def nodes := pw (succ (MinorLift.horizon a)) a.Q

def extent (T d : PTm 1) :=
  commonWidth (fillings T a.records a.Q) (width a.records a.Q) d a.fullWords

def productBody (P b T d J z : PTm 1) :=
  embedBody (natCode (coordinateBody (rows a P T d J z) (VectorJet.samples a (succ P) b)))

theorem product_body_at (P b T d J z l v : PTm 1) :
    Δ ⊢[PRAAx] inst2 (productBody a P b T d J z) v (pairT (var 0) l) ≐
      qmul (visibleNat (inst2 (rows a P T d J z) v (var 0))) (visibleNat (sample a (succ P) b l v)) := by
  unfold productBody
  rw [embedded_at]
  exact (visible_congr (coordinate_body_at _ _ _ _ _)).eqTrans (visible_mul _ _)

theorem word_agrees (P b l T d J z v : PTm 1) (hp : Δ ⊢[PRAAx] prime a.p)
    (hl : Δ ⊢[PRAAx] lt l a.degree)
    (h : Δ ⊢[PRAAx] setup T a.records a.Q) (ok : Δ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (hv : Δ ⊢[PRAAx] lt v a.fullWords) (wide : Δ ⊢[PRAAx] le (extent a T d) J) :
    Δ ⊢[PRAAx] qAgrees a.p (succ P)
      (inst2 (productBody a P b T d J z) v (pairT (var 0) l))
      (inst2 (rowSumBody grid) v (pairT (nodes a) (axis a P b l T d z))) := by
  have rhs := (row_sum_at (Γ := Δ) grid v (nodes a) (axis a P b l T d z)).eqTrans
    (row_value (matrix a T d z) a.records a.Q (MinorLift.transform a (succ P) b l) a.degree
      (succ (MinorLift.horizon a)) v)
  refine q_agree_congr (product_body_at _ _ _ _ _ _ _ _ _).eqSymm rhs.eqSymm ?_
  ipra_cases (eq_or_ne (firstRejected a.Q a.fullBase a.records v) a.Q) as [yes,no]
    with [hp,hl,h,ok,hv,wide]
  · have fit := retained_of_end _ _ _ _ yes
    refine q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp)
      (source_weight a.p (succ P) T a.records a.Q d J z v hp h ok hv fit wide) ?_
    exact q_agree_mono hp (le_succ_self _) (sample_agrees a (succ P) b l v hp hl fit)
  · have bad : _ ⊢[PRAAx] neg (retainedFits a.Q a.fullBase a.records v) :=
      .impI (.impE no.wk (first_rejected_end _ _ _ _ Prf.hyp0))
    have zeroSample := (visible_congr (sample_zero a (succ P) b l v hl no)).eqTrans
      RationalGaussianEmbedding.embed_zero
    refine q_agree_congr ?_ ?_ (q_agree_self _ qzero hp)
    · exact ((qmul_congr (.eqRefl _) zeroSample).eqTrans
        (GaussianRationalSyntheticDivision.qmul_zero_right _)).eqSymm
    · exact ((qmul_congr (MinorSource.weight_bad _ _ _ _ _ bad) (.eqRefl _)).eqTrans
        (qmul_zero_left _)).eqSymm

#print axioms product_body_at
#print axioms word_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

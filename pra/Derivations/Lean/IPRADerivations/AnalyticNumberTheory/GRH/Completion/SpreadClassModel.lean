import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassHermitian

/-! Price a discarded level by approximating its Gram matrix with
the Hermitian part of the projected family. The class mean is used
only in the bound on the character, never in the model itself. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalConjugation (point_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadGramError (inner approximation centered sub_congr)
open SpreadMatrixTrace (tr)
open SpreadMatrixCompression (energy)
open SpreadOrthogonalProjector (gram)
open SpreadProjectionPairing (orthogonal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def model (T : PTm 2) (N d k P y c : PTm n) :=
  hermitian (combination coeff T N d (pairT k P) y) d c

theorem model_trace (T : PTm 2) (N d k P y c : PTm n) :
    Γ ⊢[PRAAx] tr (model T N d k P y c) d ≐
      symmetrize c (inner coeff (character T) N (pairT k P) (pairT d y)) := by
  have e := trace_combination (Γ := Γ) coeff T N d (pairT k P) y
  exact (hermitian_trace _ _ _).eqTrans (qmul_congr (.eqRefl _) (qadd_congr e (point_congr e)))

def estimates (T p q : PTm 2) (N G k P y a b c d w : PTm n) :=
  le one N ⋏ le one G ⋏ orthogonal P N ⋏ central coeff p q N G (pairT k P) (pairT d y) ⋏
  positive (qsub (naturalPoint a) (qmul (naturalPoint (k*k)) (cell P zero zero))) ⋏
  positive (qsub (naturalPoint b) (meanEnergy (character T) p N G (pairT k P) (pairT d y))) ⋏
  le (c*(a+b)) (d*w)

theorem approximate (T p q : PTm 2) (N G k P y a b c d w h X M : PTm n)
    (data : Γ ⊢[PRAAx] estimates T p q N G k P y a b c d w)
    (ht : Γ ⊢[PRAAx] le one (h+h)) :
    let B := model T N d k P y c
    let D := centered (gram X M d) B d (h+h)
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint d) (energy D d d))) →
      (Γ ⊢[PRAAx] approximation X B M d w h) := by
  intro B D small
  unfold estimates at data
  ipra_rcases data as ⟨hN,hG,hp,hc,hx,hy,fit⟩
  have bound := principal (character T) p q N G k P (pairT d y) a b c d w hN hG hp hc hx hy fit
  have paid := positive_congr (sub_congr (.eqRefl _) (model_trace T N d k P y c).eqSymm) bound
  exact .andI ht (.andI (hermitian_star _ _ _) (.andI paid small))

#print axioms approximate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassPairing

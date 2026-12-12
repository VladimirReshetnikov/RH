import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeTrace

/-! The uncorrected Gram estimate uses the scalar pairing of
the character with the central coefficients. If its real part
is at most one above a reference pairing, the extra cost is 32d. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field nonempty)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadClassPairing (character character_at coeff hermitian_star model_trace symmetrize)
open SpreadGramError (inner subst_inner sub_congr subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_natural
  positive_congr subst_positive)
open SpreadMatrixCompression (subst_energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairing (Y : PTm 2) (G K P y : PTm n) := inner coeff Y G (pairT K P) y

def excess (x y : PTm n) :=
  let z := qsub x y
  positive (qsub (naturalPoint two) (qadd z (point z)))

ipra_subst pairing
ipra_subst excess

theorem excess_refl (x : PTm n) : Γ ⊢[PRAAx] excess x x := by
  refine positive_congr ?_ (positive_natural two)
  unfold naturalPoint
  ipra_gauss_eq

private theorem spend (x y d : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub (naturalPoint (d*num 64)) (symmetrize (num 16*d) y))
      (qmul (naturalPoint (num 16*d))
        (qsub (naturalPoint two) (qadd (qsub x y) (point (qsub x y))))) ≐
      qsub (naturalPoint (d*num 96)) (symmetrize (num 16*d) x) := by
  unfold symmetrize naturalPoint
  ipra_gauss_eq

theorem scalar_paid (U : PTm 2) (G K P z d M X y : PTm n)
    (ref : Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*num 64)) (symmetrize (num 16*d) y)))
    (h : Γ ⊢[PRAAx] excess (pairing (character U) G K P (pairT d z)) y)
    (small : Γ ⊢[PRAAx] before U G K P z d M X) :
    Γ ⊢[PRAAx] paid X (principal U G K P z d) M d := by
  refine .andI (by ipra_le!) (.andI (hermitian_star _ _ _) (.andI ?_ ?_))
  · have cost := positive_multiply _ _ (positive_natural (num 16*d)) h
    have a := positive_congr (spend _ _ _) (positive_add _ _ ref cost)
    exact positive_congr (sub_congr (.eqRefl _) (model_trace U G d K P z _).eqSymm) a
  · have eq : Γ ⊢[PRAAx] (num 16+num 16 : PTm n) ≐ num 32 := by ipra_ring
    ipra_rw [eq] using [subst_positive,subst_qsub,subst_energy,subst_centered]
    exact small

#print axioms excess_refl
#print axioms scalar_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

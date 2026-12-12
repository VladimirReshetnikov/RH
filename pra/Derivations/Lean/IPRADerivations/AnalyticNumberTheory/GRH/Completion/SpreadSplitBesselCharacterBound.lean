import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarExcess

/-! The two numerical tests give the coefficient bound used
for approximating traces or their scalar means. -/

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
open Labels.PrimeFactors (bits block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_cap (p r k s A m b H : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] le one H) (hn : Γ ⊢[PRAAx] le two (dimension r k))
    (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let N := dimension r k
    let G := survivors p N s
    let K := coefficient b
    let P := RegularFrame.ideal p N s A m
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] capped coeff G two (pairT K P)) := by
  intro N G K P size places
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have a := rank p r k s A m b H hp hb hh hn e size places
  exact coeff_cap G K P (nonempty _ _ _ f) (RegularFrame.ideal_projection _ _ _ _ _)
    (RegularFrame.price _ _ _ _ _ _ f a.andE₂)

#print axioms prime_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

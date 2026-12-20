import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-! # Nonvanishing of rational codes under Gaussian embedding -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalNonzero

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open GaussianRationalHorner (qzero)
open RationalArgmin (rationalEq)
open RationalGaussianEmbedding (embed scalarZero scalar_zero_represents zero_iff)
open RationalPrimeValuation (nonzero nonzero_iff_of_rationalEq nonzero_iff_of_representation)
open RationalSupMetric (numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Equality to zero depends only on the numerator, even for noncanonical codes. -/
theorem zero_iff_zabs (x : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (rationalEq x scalarZero) (zabs (numeratorOf x) ≐ zero) := by
  refine .andI (.impI ?_) (.impI ?_)
  · have eq := nonzero_iff_of_rationalEq (Prf.hyp0 :
      rationalEq x scalarZero :: Γ ⊢[PRAAx] rationalEq x scalarZero)
    refine .orE (zero_or_succ (zabs (numeratorOf x))) Prf.hyp0 ?_
    have rep := nonzero_iff_of_representation (Γ := Γ) (le_refl one) (scalar_zero_represents one)
    exact lt_zero_absurd _ (le_congr (.eqRefl _) (zabs_ofNat zero)
      (rep.wk.wk.iffMp (eq.wk.iffMp (Order.zero_lt_of_eq_succ Prf.hyp0))))
  · let Δ := (zabs (numeratorOf x) ≐ zero) :: Γ
    have h : Δ ⊢[PRAAx] zabs (numeratorOf x) ≐ zero := Prf.hyp0
    have parts : Δ ⊢[PRAAx] (numeratorOf x).pos ≐ (numeratorOf x).neg :=
      le_antisymm (Common.add_eq_zero_left h) (Common.add_eq_zero_right h)
    apply RationalArithmetic.value_equality
    have sz := ZT.toZ_eq (scalar_zero_represents (Γ := Δ) one)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, Q.mk_one, map_zero, map_one] at sz ⊢
    have hs : ZT.toZ Δ (numeratorOf scalarZero) = 0 := by linear_combination -sz
    rw [hs, ZT.toZ, natEq parts]
    ring

theorem ne_zero_of_nonzero (x : PTm n) (h : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] neg (embed x ≐ qzero) := by
  refine .impI ?_
  exact lt_zero_absurd _ (le_congr (.eqRefl _)
    ((zero_iff_zabs x).iffMp ((zero_iff x).iffMp Prf.hyp0)) h.wk)

theorem nonzero_of_ne_zero (x : PTm n) (h : Γ ⊢[PRAAx] neg (embed x ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero x := by
  refine .orE (zero_or_succ (zabs (numeratorOf x))) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
  exact .botE _ (h.wk.impE ((zero_iff x).iffMpr ((zero_iff_zabs x).iffMpr Prf.hyp0)))

#print axioms zero_iff_zabs
#print axioms ne_zero_of_nonzero
#print axioms nonzero_of_ne_zero

end LeanProofs.IPRA.Analysis.RationalNonzero

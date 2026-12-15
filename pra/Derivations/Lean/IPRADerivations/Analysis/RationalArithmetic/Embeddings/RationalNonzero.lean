import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-! # Nonvanishing of rational codes under Gaussian embedding -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.RationalNonzero

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open GaussianRationalHorner (qzero)
open RationalArgmin (denominator_positive rationalEq)
open RationalGaussianEmbedding (embed rational_cross scalarZero scalar_zero_represents zero_iff)
open RationalPrimeValuation (nonzero)
open RationalSupMetric (denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem value_zero_of_abs (u : ZT n) (h : Γ ⊢[PRAAx] zabs u ≐ zero) :
    ZT.toZ Γ u = 0 := by
  have left : Γ ⊢[PRAAx] monus u.pos u.neg ≐ zero :=
    le_antisymm (le_congr (.eqRefl _) h (le_add_right _ _)) (zero_le _)
  have right : Γ ⊢[PRAAx] monus u.neg u.pos ≐ zero :=
    le_antisymm (le_congr (.eqRefl _) h (le_add_left _ _)) (zero_le _)
  simp only [ZT.toZ]
  rw [natEq (le_antisymm left right)]
  ring

theorem ne_zero_of_nonzero (x : PTm n) (h : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] neg (embed x ≐ qzero) := by
  refine .impI ?_
  have eqR : ((embed x ≐ qzero) :: Γ) ⊢[PRAAx] rationalEq x scalarZero :=
    (zero_iff x).iffMp Prf.hyp0
  have cross := ZT.toZ_eq (rational_cross x scalarZero eqR)
  have sz := ZT.toZ_eq (scalar_zero_represents (Γ := ((embed x ≐ qzero) :: Γ)) one)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at cross
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, one, Q.mk_zero, Q.mk_one, map_zero, map_one] at sz
  have numZero : ZT.toZ ((embed x ≐ qzero) :: Γ) (numeratorOf x*ZT.ofNat (denominatorOf scalarZero)) = 0 := by
    have hs : ZT.toZ ((embed x ≐ qzero) :: Γ) (numeratorOf scalarZero) = 0 := by
      linear_combination -sz
    rw [ZT.toZ_mul, ZT.toZ_ofNat, cross, hs]
    ring
  have z0 : ZT.toZ ((embed x ≐ qzero) :: Γ) (ZT.ofNat zero) = 0 := by
    simp [ZT.toZ_ofNat, Q.mk_zero]
  have absZero : ((embed x ≐ qzero) :: Γ) ⊢[PRAAx] zabs (numeratorOf x)*denominatorOf scalarZero ≐ zero :=
    ((Foundations.GapDecision.zabs_mul _ _).eqTrans (congrMul (.eqRefl _) (zabs_ofNat _))).eqSymm.eqTrans
      ((zabs_congr (numZero.trans z0.symm)).eqTrans (zabs_ofNat zero))
  have posProd : ((embed x ≐ qzero) :: Γ) ⊢[PRAAx] le one (zabs (numeratorOf x)*denominatorOf scalarZero) :=
    Common.one_le_mul _ _ h.wk (denominator_positive scalarZero)
  exact lt_irrefl zero _ (le_congr (.eqRefl _) absZero posProd)

theorem nonzero_of_ne_zero (x : PTm n) (h : Γ ⊢[PRAAx] neg (embed x ≐ qzero)) :
    Γ ⊢[PRAAx] nonzero x := by
  refine .orE (zero_or_succ (zabs (numeratorOf x))) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
  have nx0 : ZT.toZ ((zabs (numeratorOf x) ≐ zero) :: Γ) (numeratorOf x) = 0 :=
    value_zero_of_abs (numeratorOf x) Prf.hyp0
  have sz := ZT.toZ_eq (scalar_zero_represents (Γ := ((zabs (numeratorOf x) ≐ zero) :: Γ)) one)
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, one, Q.mk_zero, Q.mk_one, map_zero, map_one] at sz
  have eqR : ((zabs (numeratorOf x) ≐ zero) :: Γ) ⊢[PRAAx] rationalEq x scalarZero := by
    apply RationalArithmetic.value_equality
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat]
    have hs : ZT.toZ ((zabs (numeratorOf x) ≐ zero) :: Γ) (numeratorOf scalarZero) = 0 := by
      linear_combination -sz
    rw [nx0, hs]
    ring
  exact .botE _ (h.wk.impE ((zero_iff x).iffMpr eqR))

#print axioms ne_zero_of_nonzero
#print axioms nonzero_of_ne_zero

end LeanProofs.IPRA.Analysis.RationalNonzero

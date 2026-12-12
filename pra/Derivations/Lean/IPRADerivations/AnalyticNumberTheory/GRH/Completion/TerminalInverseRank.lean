import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantDeficiency
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseProducer

/-! Nonvanishing of a rational determinant yields full computed rank for
both the multiplication matrix and local basis checks. On the corrected
Gram matrix, nonvanishing reduces to nonvanishing of its three factors. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_mul zabs_ofNat)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open GaussianRationalHorner (qzero)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantDeficiency (full_rank_of_nonzero)
open Primes (prime)
open RationalArgmin (denominator_positive rationalEq)
open RationalGaussianEmbedding (embed rational_cross scalarZero scalar_zero_represents zero_iff)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix matrix_shape)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open RationalSupMetric (denominatorOf numeratorOf)
open TerminalCrossScalar (ready shaped)

namespace TerminalInverseRank

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_two : Γ ⊢[PRAAx] prime two := by
  unfold prime
  refine .andI (le_refl two) (.allI ?_)
  ipra_enter [hge,hlt,_hdvd]
  exact le_lt_absurd _ hge (by simpa only [Syn.shift, two, one, PTm.subst_succ, PTm.subst_zero] using hlt)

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

theorem full_of_nonzero (B m : PTm n) (h : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] TerminalLocalSingleRank.full B m := by
  unfold TerminalLocalSingleRank.full
  have neq : Γ ⊢[PRAAx] neg (scalarDet (matrix B m m) m ≐ qzero) :=
    .impI ((ne_zero_of_nonzero _ h).wk.impE ((determinant_embedding B m).wk.eqTrans Prf.hyp0))
  exact full_rank_of_nonzero (matrix B m m) m (matrix_shape B m m) neq

theorem regular_of_nonzero (A m : PTm n) (h : Γ ⊢[PRAAx] nonzero (determinant A m)) :
    Γ ⊢[PRAAx] TerminalInverseColumn.regular A m :=
  full_of_nonzero A m h

#print axioms ne_zero_of_nonzero
#print axioms nonzero_of_ne_zero
#print axioms full_of_nonzero
#print axioms regular_of_nonzero

end TerminalInverseRank

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

theorem nonzero_of_factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (hg : Γ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (hz : Γ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree)) :
    Γ ⊢[PRAAx] nonzero (a.q r) :=
  (TerminalCorrectedElement.valuation two a.F a.D a.G a.Z a.degree (a.auxiliary r)
    TerminalInverseRank.prime_two hm (sequence_length _ _ _) (shaped _ _)
    (ready _ _ _ _ _ hm).andE₂.andE₂ (shaped _ _) (shaped _ _) hd hg hz).andE₁

theorem full_of_nonzero (r : PTm n) (h : Γ ⊢[PRAAx] nonzero (a.q r)) :
    Γ ⊢[PRAAx] a.full r :=
  TerminalInverseRank.regular_of_nonzero (a.A r) a.degree h

theorem full_of_factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hd : Γ ⊢[PRAAx] nonzero (norm a.F a.D a.degree))
    (hg : Γ ⊢[PRAAx] nonzero (norm a.F a.G a.degree))
    (hz : Γ ⊢[PRAAx] nonzero (norm a.F a.Z a.degree)) :
    Γ ⊢[PRAAx] a.full r :=
  a.full_of_nonzero r (a.nonzero_of_factors r hm hd hg hz)

#print axioms nonzero_of_factors
#print axioms full_of_nonzero
#print axioms full_of_factors

end TerminalCorrectedGram.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH

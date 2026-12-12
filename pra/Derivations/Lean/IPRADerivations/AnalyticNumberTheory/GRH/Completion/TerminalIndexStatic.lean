import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTables

/-! The effective index is a multiple of the full power. If the
unpowered inverse determinant already meets the per-step bound,
the paid coefficient test follows for every outer exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed_eq_iff scalarOne)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ subst_power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalIndexEffective (request)
open TerminalIndexedAction (action subst_action)
open TerminalIndexedMatrix (same lift subst_same subst_lift)
open TerminalLocalRemainder (iterate)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalWeightedCompanion (rows subst_rows)
open TerminalWeightedScalar (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digits {p c F U A m : PTm n}
    (e : Γ ⊢[PRAAx] same (action F U m) (lift A m) m)
    (int : Γ ⊢[PRAAx] matrix p c A m) :
    Γ ⊢[PRAAx] rows p c U m := by
  unfold rows
  ipra_enter [hi] with [e,int] using [subst_same,subst_action,subst_lift,subst_matrix]
  ipra_scope i sh Δ shifting [F,U,A,m]
  have h := slot_range m' i hi
  have hm := le_trans (Common.one_le_succ i) hi
  have t := (TerminalIndexedReadback.first_cell F' U' m' i hi).eqSymm.eqTrans
    ((TerminalIndexedMatrix.get e h hm).eqTrans (matrix_lookup A' m' m' _ _ h hm))
  exact TerminalWeightedChange.transfer _ _ _ _ ((embed_eq_iff _ _).iffMp t)
    (TerminalWeightedScalar.get _ _ _ _ _ _ int h hm)

theorem ratio_power (p a j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] power (ratio p a zero) j ≐ ratio p (j*a) zero := by
  ipra_induct_upto j (by trivial) using [subst_power]
  · refine (power_zero _).eqTrans ?_
    ipra_rw [zero_mul a]
    have e : Γ ⊢[PRAAx] ratio p zero zero ≐ scalarOne := by
      ipra_congr (RationalIntegerNormalization.normalize (ZT.ofNat (var 0)) (var 0) : PTm 1)
        with [pw_zero p] using [ratio,scalarOne,RationalIntegerNormalization.subst_normalize]
    exact e.eqSymm
  · ipra_step [ih,_hi] with [hp] using [Fermat.subst_prime,subst_power]
    refine (power_succ _ _).eqTrans ((RationalAlgebra.multiply_congr ih (.eqRefl _)).eqTrans
      ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
    ipra_rw [succ_mul (var 0 : PTm (n+1)) (Syn.shift a),zero_add (zero : PTm (n+1))]

theorem static (s : SourceData) (P τ h : PTm 1) (p x F U m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hu : Γ ⊢[PRAAx] rowShape U m zero)
    (f : Γ ⊢[PRAAx] TerminalLocalCompanion.rows p F m)
    (a : Γ ⊢[PRAAx] rows p (ratio p (request s one τ h p x) zero) U m) :
    Γ ⊢[PRAAx] rows p (ratio p (request s P τ h p x) zero) (iterate F U m scalarOne (scalarAt P x)) m := by
  have step := TerminalWeightedStandard.matrix _ _ _ _ _ hp hm hf hu f a
  have paid := TerminalWeightedPower.powered p _ _ m (scalarAt P x) hp step
  have e := TerminalLatticeAction.powered F U m (scalarAt P x) hm len hf hu
  unfold TerminalLatticeAction.law TerminalIndexedAction.power at e
  have d := digits e paid
  have eq : Γ ⊢[PRAAx] scalarAt P x*request s one τ h p x ≐ request s P τ h p x := by
    have oneAt : scalarAt one x = one := by simp only [scalarAt,one,PTm.subst_succ,PTm.subst_zero]
    dsimp only [request]
    rw [oneAt]
    ipra_ring
  ipra_rw [ratio_power p (request s one τ h p x) (scalarAt P x) hp,eq] at d using [subst_rows]
  exact d

#print axioms digits
#print axioms ratio_power
#print axioms static

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

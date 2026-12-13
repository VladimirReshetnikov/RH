import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseRank

/-! Prove closure of real nonzero Gaussian values under finite products. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_of_representation value_multiply)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open RationalGaussianEmbedding (axis subst_axis axis_congr axis_multiply canonical_axis_roundtrip)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open TerminalInverseRank (prime_two)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realNonzero (z : PTm n) := axis z ⋏ nonzero (fstT z)
ipra_subst realNonzero

theorem realNonzero_qf (z : PTm n) : (realNonzero z).QF := by
  simp [realNonzero,axis,RationalArgmin.rationalEq,nonzero,le,Fm.QF]

theorem realNonzero_congr {z w : PTm n} (e : Γ ⊢[PRAAx] z ≐ w)
    (h : Γ ⊢[PRAAx] realNonzero w) : Γ ⊢[PRAAx] realNonzero z := by
  ipra_rw [e] using [subst_realNonzero]
  exact h

theorem realNonzero_one : Γ ⊢[PRAAx] realNonzero (qone : PTm n) := by
  refine .andI RationalGaussianEmbedding.axis_one ?_
  have e : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ natCode one :=
    (congrFst RationalGaussianEmbedding.embed_one.eqSymm).eqTrans ((fst_pair _ _).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed
        _ _ (le_refl one))))
  ipra_rw [e] using [subst_nonzero]
  exact (value_of_representation two _ one (ZT.ofNat one) prime_two
    (le_congr (.eqRefl _) (zabs_ofNat one).eqSymm (le_refl _)) (le_refl _) (natCode_represents _)).andE₁

theorem realNonzero_mul {u z : PTm n} (hc : Γ ⊢[PRAAx] canonical z)
    (hu : Γ ⊢[PRAAx] realNonzero u) (hz : Γ ⊢[PRAAx] realNonzero z) :
    Γ ⊢[PRAAx] realNonzero (qmul u z) := by
  refine .andI (axis_multiply _ _ hu.andE₁ hz.andE₁) ?_
  have e := (congrFst (qmul_congr (.eqRefl u)
    (canonical_axis_roundtrip z hc hz.andE₁).eqSymm)).eqTrans
      (RationalGaussianRealPart.real_product _ _)
  ipra_rw [e] using [subst_nonzero]
  exact (value_multiply two _ _ prime_two hu.andE₂ hz.andE₂).andE₁

theorem realNonzero_product (A : PTm 2) (N y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      realNonzero (inst2 A (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] realNonzero (qprod A N y) := by
  ipra_induct_upto N (realNonzero_qf _) using [subst_realNonzero,subst_qprod]
  · exact realNonzero_congr (product_zero _ _) realNonzero_one
  · ipra_step [ih,hi] using [subst_realNonzero,subst_qprod]
    refine realNonzero_congr ((product_succ _ _ _).eqTrans
      (GaussianRationalPowerAlgebra.qmul_commutative _ _)) ?_
    exact realNonzero_mul (product_canonical _ _ _) (h.allOpen.wk.wk.impE hi) ih

#print axioms realNonzero_qf
#print axioms realNonzero_congr
#print axioms realNonzero_one
#print axioms realNonzero_mul
#print axioms realNonzero_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNatural
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Nonvanishing of finite products on the real axis, including products
whose entries are known only at term indices of an arithmetic model. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GaussianRealProducts

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open RationalPrimeValuation (nonzero subst_nonzero nonzero_one nonzero_multiply)
open GaussianRationalHorner (qmul canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianRationalFiniteProduct (product_canonical qprod subst_qprod product_zero product_succ)
open RationalGaussianEmbedding (axis subst_axis axis_multiply canonical_axis_roundtrip)
open GaussianRationalSyntheticBounds (natCode)
open GaussianNatural (visibleNat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realNonzero (z : PTm n) := axis z ⋏ nonzero (fstT z)
ipra_subst realNonzero

theorem realNonzero_qf (z : PTm n) : (realNonzero z).QF := by
  simp [realNonzero,axis,RationalArgmin.rationalEq,nonzero,le,Fm.QF]

theorem realNonzero_congr {z w : PTm n} (e : Γ ⊢[PRAAx] z ≐ w)
    (h : Γ ⊢[PRAAx] realNonzero w) : Γ ⊢[PRAAx] realNonzero z := by
  ipra_rw [e] using [subst_realNonzero]
  exact h

theorem fst_visible (a : PTm n) :
    Γ ⊢[PRAAx] fstT (visibleNat a) ≐ natCode a :=
  (fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point _
    (RationalNormalForm.normalize_well_formed _ _ (le_refl _)))

theorem realNonzero_one : Γ ⊢[PRAAx] realNonzero (qone : PTm n) := by
  refine .andI RationalGaussianEmbedding.axis_one ?_
  have e := (congrFst (RationalGaussianEmbedding.embed_one (Γ := Γ) (n := n)).eqSymm).eqTrans
    (fst_visible one)
  exact RationalPrimeValuation.nonzero_congr e.eqSymm nonzero_one

theorem fst_mul_of_axis (u z : PTm n) (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] axis z) :
    Γ ⊢[PRAAx] fstT (qmul u z) ≐ RationalArithmetic.multiply (fstT u) (fstT z) :=
  (congrFst (qmul_congr (.eqRefl u) (canonical_axis_roundtrip z hc hz).eqSymm)).eqTrans
    (RationalGaussianRealPart.real_product _ _)

theorem realNonzero_mul {u z : PTm n} (hc : Γ ⊢[PRAAx] canonical z)
    (hu : Γ ⊢[PRAAx] realNonzero u) (hz : Γ ⊢[PRAAx] realNonzero z) :
    Γ ⊢[PRAAx] realNonzero (qmul u z) := by
  refine .andI (axis_multiply _ _ hu.andE₁ hz.andE₁) ?_
  exact RationalPrimeValuation.nonzero_congr (fst_mul_of_axis _ _ hc hz.andE₁).eqSymm
    (nonzero_multiply hu.andE₂ hz.andE₂)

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

variable {M : PRAModel} {x : M.V}

theorem product_in_model (A : PTm 2) (N y : PTm 1)
    (h : ∀ i : PTm 1, lt i N ∈ theory M x → realNonzero (inst2 A i y) ∈ theory M x) :
    realNonzero (qprod A N y) ∈ theory M x := by
  have f : Fm.all (lt (var 0) (Syn.shift N) ⟶
      realNonzero (inst2 A (var 0) (Syn.shift y))) ∈ theory M x := by
    refine (bounded_iff M x _ ?_ N).mpr ?_
    · exact realNonzero_qf _
    simp only [subst_realNonzero,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact h
  exact of_derivation (ipra_uses [f]) (realNonzero_product A N y Prf.hyp0)

#print axioms fst_visible
#print axioms fst_mul_of_axis
#print axioms realNonzero_qf
#print axioms realNonzero_congr
#print axioms realNonzero_one
#print axioms realNonzero_mul
#print axioms realNonzero_product
#print axioms product_in_model

end LeanProofs.IPRA.Analysis.GaussianRealProducts

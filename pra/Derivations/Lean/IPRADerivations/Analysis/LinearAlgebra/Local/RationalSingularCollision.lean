import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectEnumeration
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingularResidue
import IPRADerivations.Core.Descent
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections

/-! # A collision of square matrix keys modulo a prime

Multiplication by B maps the interval of square matrix keys into
itself. An injection would hit the identity key, even when the
dimension and prime are nonstandard. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedRange boundedInjective bounded_preimage_spec)
open LeanProofs.IPRA.Foundations.GeneratedModels
  (theory boundedInto_iff boundedInjective_iff mem_and_iff mem_neg_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matMul subst_matMul)

private def productKeys (B d p : PTm 1) : PTm 2 :=
  let lift (u : PTm 1) := inst1 u (var 1 : PTm 2)
  rectKey (matMul (lift B) (readRect (lift p) (lift d) (lift d) (var 0))
    (lift d) (lift d) (lift d)) (lift d) (lift d) (lift p)

private theorem productKeys_at (B d p i : PTm 1) :
    inst2 (productKeys B d p) i (var 0) = rectKey (matMul B (readRect p d d i) d d d) d d p := by
  simp only [inst2,productKeys,subst_rectKey,subst_matMul,subst_readRect,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

variable {M : PRAModel} {x : M.V} {p B d : PTm 1}

theorem square_collision (hp : prime p ∈ theory M x) (ib : integerRect B d d ∈ theory M x)
    (div : dvd p (weight B d) ∈ theory M x) :
    ∃ i j, lt i (pw (pw p d) d) ∈ theory M x ∧ lt j (pw (pw p d) d) ∈ theory M x ∧
      (i ≐ j) ∉ theory M x ∧
      (rectKey (matMul B (readRect p d d i) d d d) d d p ≐
        rectKey (matMul B (readRect p d d j) d d d) d d p) ∈ theory M x := by
  by_contra no
  let N := pw (pw p d) d
  have pos := ipra_fact [hp] => le_trans Common.one_le_two hp.andE₁
  have range : boundedRange (productKeys B d p) N (var 0) ∈ theory M x := by
    apply boundedInto_iff.mpr
    intro i _
    rw [productKeys_at]
    ipra_derive [pos]
    exact rectKey_lt _ _ _ pos
  have inj : boundedInjective (productKeys B d p) N (var 0) ∈ theory M x := by
    apply boundedInjective_iff.mpr
    intro i j hi hj hit
    rw [productKeys_at,productKeys_at] at hit
    exact Classical.byContradiction fun ne => no ⟨i,j,hi,hj,ne,hit⟩
  have target := ipra_fact [pos] => rectKey_lt (identityMat d) d d pos
  have pre := ipra_fact [range,inj,target] =>
    bounded_preimage_spec _ N _ _ range inj target
  have hit := (mem_and_iff.mp pre).2
  rw [productKeys_at] at hit
  refine (mem_neg_iff.mp ?_) hit
  ipra_derive [hp,ib,div]
  exact no_identity_key hp ib (readRect_integer _ _ _ _) div

#print axioms square_collision

end LeanProofs.IPRA.Analysis.RationalLatticeBox

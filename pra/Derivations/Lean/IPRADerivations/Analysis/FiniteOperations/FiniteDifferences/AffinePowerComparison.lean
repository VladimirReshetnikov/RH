import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffinePowerTable
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteComparisonVariation

/-! # Comparing an affine power with a scaled absolute value

Multiplication by a fixed natural L preserves the degree of the
comparison table, even when L is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (zabs zabs_congr zabs_scale)
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open NaturalMinimum (choose)
open RowVariation (entry differences affine affine_zero boundedIndicator)

theorem scaled_value {Γ : List (Fm PTm 1)} (T : ZT 2) (L i : PTm 1) :
    Γ ⊢[PRAAx] zabs (entry (affine T (ZT.ofNat L) (ZT.ofNat zero)) zero (pairT i (var 0))) ≐
      L * zabs (entry T zero (pairT i (var 0))) := by
  have e : Γ ⊢[PRAAx] ZT.eq (entry (affine T (ZT.ofNat L) (ZT.ofNat zero)) zero (pairT i (var 0)))
      (ZT.ofNat L * entry T zero (pairT i (var 0))) := by
    ipra_zlc affine_zero T (ZT.ofNat L) (ZT.ofNat zero) i
  exact (zabs_congr (ZT.toZ_eq e)).eqTrans (zabs_scale _ _)

theorem power_comparison {M : PRAModel} {x : M.V} {T : ZT 2} {p : PTm 2} {d N : PTm 1}
    (a b : ZT 1) (L : PTm 1) (h : differences M x T d N)
    (read : ∀ i, le i N ∈ theory M x → (inst2 p i (var 0) ≐
      choose (pw (zabs (a + ZT.ofNat i * b)) d) (L * zabs (entry T zero (pairT i (var 0)))))
        ∈ theory M x) :
    boundedIndicator M x p N ((d+d)+(d+d)) := by
  have hd : le d d ∈ theory M x := of_derivation .nil (le_refl d)
  refine (power_differences a b N hd).abs_le (h.affine (ZT.ofNat L) (ZT.ofNat zero)) ?_
  intro i hi
  ipra_derive [e := read i hi]
  exact e.eqTrans (Common.congrEqb (congrMonus (power_value a b d d i).eqSymm
    (scaled_value T L i).eqSymm) (.eqRefl zero))

#print axioms scaled_value
#print axioms power_comparison

end LeanProofs.IPRA.Analysis.AffineDifference

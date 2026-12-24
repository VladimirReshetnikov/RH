import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.IndicatorVariation
import IPRADerivations.Core.SumTactics

/-! # From a variation bound to an internal decreasing term

Subtract the variation of each prefix from the total allowance.
The full variation bound ensures no prefix exhausts more than
the available amount. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalDistance

open LeanProofs.IPRA.SumTactics (sum_split_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem V_mono (f : PTm 2) (y : PTm n) {p N : PTm n} (h : Γ ⊢[PRAAx] le p N) :
    Γ ⊢[PRAAx] le (V f p y) (V f N y) :=
  le_congr (.eqRefl _) (sum_split_of_le _ h).eqSymm (le_add_right _ _)

theorem V_succ (f : PTm 2) (i y : PTm n) :
    Γ ⊢[PRAAx] V f (succ i) y ≐ V f i y + absd (inst2 f i y) (inst2 f (succ i) y) := by
  simpa only [V,inst2_adB,inst2_shiftBody] using
    sum_succ' (Γ := Γ) (adB f (shiftBody f)) i y

def remaining (f : PTm 2) (K : PTm 1) : PTm 2 :=
  monus (inst1 K (var 1)) (V f (var 0) (var 1))

theorem remaining_at (f : PTm 2) (K i : PTm 1) :
    inst2 (remaining f K) i (var 0) = monus K (V f i (var 0)) := by
  simp only [remaining,inst2,PTm.subst_monus,subst_V,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

theorem boundedIndicator.of_variation {M : PRAModel} {x : M.V} {f : PTm 2} {N K : PTm 1}
    (bit : ∀ i, le i N ∈ theory M x → le (inst2 f i (var 0)) one ∈ theory M x)
    (total : le (V f N (var 0)) K ∈ theory M x) : boundedIndicator M x f N K := by
  refine ⟨bit,remaining f K,?_,?_⟩
  · intro i hi
    rw [remaining_at,remaining_at]
    ipra_derive [hi,total]
    have cap := le_trans (V_mono f (var 0) hi) total
    have split := (eq_add_of_le cap).eqTrans
      ((congrAdd (V_succ _ _ _) (.eqRefl _)).eqTrans (add_assoc _ _ _))
    exact Order.le_of_eq (Common.monus_of_eq split).eqSymm
  · rw [remaining_at]
    ipra_derive []
    exact Common.monus_le_self _ _

#print axioms V_mono
#print axioms V_succ
#print axioms boundedIndicator.of_variation

end LeanProofs.IPRA.Analysis.RowVariation

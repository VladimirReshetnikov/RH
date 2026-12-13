import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetKernel

/-! Move the source factorial onto the divided-power coefficient and
extract the direction factorial. Real projection commutes with rational scaling. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (real_product)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply multiply_guard)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalSumConstants (multiply_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_factor (a x y : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] multiply (natCode a) (multiply (multiply (inverseNat a) x) y) ≐ multiply x y := by
  refine (multiply_congr (.eqRefl _) (multiply_associative _ _ _)).eqTrans ?_
  refine (multiply_associative _ _ _).eqSymm.eqTrans ?_
  refine (multiply_congr (inverse_nat a ha) (.eqRefl _)).eqTrans ?_
  exact (multiply_commutative _ _).eqTrans (multiply_one_right _ (multiply_guard _ _))

theorem kernel_action (a b P K t : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hk : Γ ⊢[PRAAx] K ≐ qmul (reciprocalWeight a) P) :
    Γ ⊢[PRAAx] multiply (fstT P) (multiply (natCode b) t) ≐
      multiply (natCode a) (multiply (multiply (natCode b) (fstT K)) t) := by
  have proj := (congrFst (hk.eqTrans (qmul_commutative _ _))).eqTrans
    ((real_product _ (inverseNat a)).eqTrans (multiply_commutative _ _))
  refine (cancel_factor _ _ _ ha).eqSymm.eqTrans ?_
  refine multiply_congr (.eqRefl _) ?_
  refine (multiply_congr proj.eqSymm (.eqRefl _)).eqTrans ?_
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    (multiply_congr (multiply_commutative _ _) (.eqRefl _))

#print axioms cancel_factor
#print axioms kernel_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

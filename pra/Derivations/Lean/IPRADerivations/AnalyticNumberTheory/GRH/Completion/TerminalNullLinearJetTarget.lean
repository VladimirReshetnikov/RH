import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearJetTranspose

/-! At a target degree below the chosen bound, compare with the
entry of the polynomial product itself. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open RationalPolynomialPowers (power)
open RationalPolynomialProductGaussianEmbedding (product product_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm 1)}

theorem order_pullback_target (R : PTm 2) (W A N J M t U d H i h : PTm 1)
    (dual : Δ ⊢[PRAAx] dualWeights R M t U d H i J (var 0)) :
    let P := orderImage M t U d H W A N h J
    Δ ⊢[PRAAx] inst2 (orderPullback R W A N J) h (var 0) ≐
      fstT (exponentCoefficient P (d*H) i) := by
  have eq := order_image_coefficient (Γ := Δ) R W A N J M t U d H i h (var 0 : PTm 1)
    (by simp only [slot_inst]; exact dual)
  simp only [slot_inst] at eq
  exact eq

theorem order_pullback_product (R : PTm 2) (W A N J M t U d H i h V X E k : PTm 1)
    (dual : Δ ⊢[PRAAx] dualWeights R M t U d H i J (var 0))
    (bound : Δ ⊢[PRAAx] le k E)
    (matchP : Δ ⊢[PRAAx] fstT (exponentCoefficient (orderImage M t U d H W A N h J) (d*H) i) ≐
      entry (product V (power X E h) E (h*E)) k) :
    Δ ⊢[PRAAx] inst2 (orderPullback R W A N J) h (var 0) ≐ orderCoefficient V X E k h :=
  (order_pullback_target _ _ _ _ _ _ _ _ _ _ _ _ dual).eqTrans
    (matchP.eqTrans (product_lookup _ _ _ _ _ (le_trans bound (le_add_right _ _))))

theorem direction_weights_at (Y G C m Q N d i j : PTm 1) :
    let U := volume Q N m
    let K := directionKernel Y G C m Q N (succ d) i
    inst2 (directionWeights Y G C m Q N d i) j (var 0 : PTm 1) =
      pullbackEntry d U K (d * pw (succ d) U) j := by
  intro U K
  have read (X : PTm 1) : Syn.subst ![j,var 0] (inst1 X (var 1)) = X := by
    simp only [subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,slot_inst]
  simp only [directionWeights,kernelWeights,inst2,subst_pullbackEntry,read,
    Syn.subst_var,Matrix.cons_val_zero,U,K]

#print axioms order_pullback_target
#print axioms order_pullback_product
#print axioms direction_weights_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

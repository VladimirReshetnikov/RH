import IPRADerivations.Algebra.FiniteSeries.MatrixPrograms
import IPRADerivations.Algebra.FiniteSeries.ProductStrides
import IPRADerivations.Algebra.FiniteSeries.FourierRows

/-! # One copy of the Fourier matrix as a product over powers

The flat product uses index w*h+c. Holding c fixed selects exactly
the factors in the orbit product with copy index c. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def representsMatrix (g : PTm 2) (q F R S d L M x : PTm n) :=
  Fm.all (inst2 g (var 0) (Syn.shift x) ≐ networkForm (Syn.shift q) (Syn.shift F)
    (Syn.shift R) (Syn.shift S) (Syn.shift d) (Syn.shift L) (Syn.shift M) (var 0))
omit [Coefficients] in
ipra_subst representsMatrix [subst_inst2,subst_networkForm,Syn.subst_shift,Syn.shift_subst]

theorem represents_matrix_at (g : PTm 2) (q F R S d L M x i : PTm n)
    (rows : Γ ⊢[PRAAx] representsMatrix g q F R S d L M x) :
    Γ ⊢[PRAAx] inst2 g i x ≐ networkForm q F R S d L M i := by
  ipra_elim rows at i using [representsMatrix,subst_inst2,subst_networkForm]

theorem matrix_program_rows {Δ : List (Fm PTm 1)} (q F R S d L M : PTm 1) :
    Δ ⊢[PRAAx] representsMatrix (matrixProgram q F R S d L M) q F R S d L M (var 0) := by
  unfold representsMatrix
  ipra_enter
  rw [inst2_vars]
  exact .eqRefl _

def formStrideData (q F R S d L w m x A : PTm n) :=
  strideProductData q F R S (wordLength d L) w m (tripleData q F R S d L A x)
omit [Coefficients] in
ipra_subst formStrideData [subst_strideProductData,subst_wordLength,subst_tripleData]

theorem form_product_strides (g : PTm 2) (q F R S d L w m x A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] formProduct g q F R S d L (w*m) x A ≐
      jetProduct (strideProductBody (evalFormBody g)) q F R S (wordLength d L) w
        (formStrideData q F R S d L w m x A) :=
  jet_product_strides _ _ _ _ _ _ _ _ _ hq hF hR

theorem fourier_product_stride (f g : PTm 2) (q F R S Z d L t m K a w c y x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hc : Γ ⊢[PRAAx] lt c w) (hL : Γ ⊢[PRAAx] le L (t*w))
    (rows : Γ ⊢[PRAAx] representsMatrix g q F R S d L
      (copyMatrix q F t m w (fourierTable q F R S t m Z K a)) x) :
    Γ ⊢[PRAAx] inst2 (strideProductBody (evalFormBody g)) c
      (formStrideData q F R S d L w m x (scalarPowerSeries f q F R S (coeffUnit q F R S) (succ d) y)) ≐
      fourierProduct f q F R S Z d L t m K a w c y := by
  refine (stride_product_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hh] with [hq,hF,hR,hm,hc,hL,rows] using
    [subst_tripleData,subst_representsMatrix,subst_copyMatrix,subst_fourierTable,
     subst_orbitProductData,subst_fourierProductData,subst_scalarPowerSeries,subst_coeffUnit,pw]
  refine (stride_cell_at _ _ _ _ _).eqTrans ((eval_form_body _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((orbit_row_at _ _ _ _ _ _ _ _).eqTrans
    (fourier_factor_at _ _ _ _ _ _ _ _ _ _ _ _ _ _)).eqSymm
  exact eval_jet_congr _ _ _ _ _ _
    ((represents_matrix_at _ _ _ _ _ _ _ _ _ _ rows).eqTrans
      (fourier_argument_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm hh hc hL).eqSymm) (.eqRefl _)

#print axioms represents_matrix_at
#print axioms matrix_program_rows
#print axioms form_product_strides
#print axioms fourier_product_stride

end LeanProofs.IPRA.Algebra.FiniteSeries

import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowRecovery
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortGramBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralTranslate

/-! # Two integral coefficient arrays computed from a frame

At row i, Y supplies the regular matrix of the frame. V supplies
one rational column per block. Use the same integral Gram operator
for the reference columns and for the translates of V. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalArgmin (rationalLE subst_rationalLE)
open RationalIntegralBlocks (integerRect subst_integerRect integer_gram_unit
  integer_gram_translate integer_column_block)
open RationalKroneckerProduct (kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def frameArgs (H U h x : PTm n) := pairT H (pairT U (pairT h x))

ipra_subst frameArgs [subst_pairT]

def referenceBlock (Y : PTm 2) (H U h x i k : PTm n) :=
  let G := blockGram H (inst2 Y i x) U h
  imageBlock G (stdCol (U*h) (rem k U*h)) U h (quo k U)

def shiftedBlock (Y V : PTm 2) (H U h x i k : PTm n) :=
  let G := blockGram H (inst2 Y i x) U h
  let v := inst2 V (rem k U) (pairT i x)
  imageBlock G (translated v (U*h)) U h (quo k U)

ipra_subst referenceBlock [subst_imageBlock,subst_blockGram,subst_stdCol,subst_inst2,rem,quo,subst_ap2]
ipra_subst shiftedBlock [subst_imageBlock,subst_blockGram,subst_translated,subst_inst2,subst_pairT,
  rem,quo,subst_ap2]

private def columns (W : PTm 6) : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) W

def gramColumns (Y : PTm 2) :=
  columns (referenceBlock Y (var 2) (var 3) (var 4) (var 5) (var 1) (var 0))

def translatedColumns (Y V : PTm 2) :=
  columns (shiftedBlock Y V (var 2) (var 3) (var 4) (var 5) (var 1) (var 0))

theorem gram_columns_at (Y : PTm 2) (H U h x i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (gramColumns Y) k (pairT i (frameArgs H U h x)) ≐
      referenceBlock Y H U h x i k := by
  refine (subst_pairVector_eq (k := 4) (referenceBlock Y (var 2) (var 3) (var 4)
    (var 5) (var 1) (var 0)) k ![i,H,U,h,x]).eqTrans ?_
  rw [subst_referenceBlock]
  exact .eqRefl _

theorem translated_columns_at (Y V : PTm 2) (H U h x i k : PTm n) :
    Γ ⊢[PRAAx] inst2 (translatedColumns Y V) k (pairT i (frameArgs H U h x)) ≐
      shiftedBlock Y V H U h x i k := by
  refine (subst_pairVector_eq (k := 4) (shiftedBlock Y V (var 2) (var 3) (var 4)
    (var 5) (var 1) (var 0)) k ![i,H,U,h,x]).eqTrans ?_
  rw [subst_shiftedBlock]
  exact .eqRefl _

def integralImages (G : PTm n) (V : PTm 2) (U m t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift U) ⟶
    integerRect (matMul (Syn.shift G) (inst2 V (var 0) (Syn.shift t))
      (Syn.shift m) (Syn.shift m) one) (Syn.shift m) one)

ipra_subst integralImages [subst_integerRect,subst_matMul,subst_inst2]

def shortFrame (Y V : PTm 2) (H U h E x i : PTm n) :=
  let G := blockGram H (inst2 Y i x) U h
  let m := U*h
  rationalLE (blockNorm H (inst2 Y i x) U h) (natCode E) ⋏
    integerRect G m m ⋏ integralImages G V U m (pairT i x)

ipra_subst shortFrame [subst_rationalLE,subst_blockNorm,subst_natCode,subst_integerRect,
  subst_blockGram,subst_integralImages,subst_pairT,subst_inst2]

theorem integral_images_at (G : PTm n) (V : PTm 2) (U m t j : PTm n)
    (a : Γ ⊢[PRAAx] integralImages G V U m t) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] integerRect (matMul G (inst2 V j t) m m one) m one := by
  ipra_elim a at j with [hj] using [integralImages,subst_integerRect,subst_matMul,subst_inst2]

theorem integral_blocks (Y V : PTm 2) (H U h E x i k : PTm n)
    (a : Γ ⊢[PRAAx] shortFrame Y V H U h E x i) (hh : Γ ⊢[PRAAx] le one h)
    (hk : Γ ⊢[PRAAx] lt k (U*U)) :
    Γ ⊢[PRAAx] integerRect (referenceBlock Y H U h x i k) h one ⋏
      integerRect (shiftedBlock Y V H U h x i k) h one := by
  let G := blockGram H (inst2 Y i x) U h
  have hi := kron_quo_lt hk
  have hj := (div_mod_at (x := k) (lt_factor_right hk)).andE₂
  have pos := lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hj hh)
  have g := a.andE₂.andE₁
  have y := integral_images_at G V U _ _ _ a.andE₂.andE₂ hj
  exact .andI (integer_column_block _ _ _ _ (integer_gram_unit G _ _ g pos) hi)
    (integer_column_block _ _ _ _ (integer_gram_translate G _ _ g y) hi)

#print axioms gram_columns_at
#print axioms translated_columns_at
#print axioms subst_shortFrame
#print axioms integral_images_at
#print axioms integral_blocks

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexChoice
import IPRADerivations.Foundations.PositiveRadixPair

/-! # Decoding bounded indices for a product in an integral algebra

The low digit proposes an index. Test it against the norm of the
remaining column and interpolate at the accepted index. The two
resulting norm quotients are coprime to both indices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (choose subst_choose choose_bounds)
open LeanProofs.IPRA.Foundations.PositiveRadixPair (index subst_index word subst_word index_bounds)
open RationalDigitColumns (column subst_column)
open RationalIntegralBlocks (integerRect integerBasis)
open RationalIntegralRepresentation
  (norm subst_norm adjust subst_adjust adjust_choice goodClean clean_product integer_product)
open RationalStarAlgebraTraceForm (isRatAlg algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m C : PTm n}

def size (m C : PTm n) := C * pw (C*C) m
def input (m C x : PTm n) := column m (C*C) (word C x)
def accepted (E m C x : PTm n) := choose (index C x) (norm E m (input m C x))
def element (E e m C x : PTm n) := adjust e m (input m C x) (accepted E m C x) C
def joint (E m C x y : PTm n) := accepted E m C x * accepted E m C y
def combined (E e m C x y : PTm n) :=
  algMul E m (element E e m C x) (element E e m C y)

ipra_subst size [pw,subst_ap2]
ipra_subst input [subst_column,subst_word]
ipra_subst accepted [subst_choose,subst_index,subst_norm,subst_input]
ipra_subst element [subst_adjust,subst_input,subst_accepted]
ipra_subst joint [subst_accepted]
ipra_subst combined [subst_algMul,subst_element]

theorem size_pos (m : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (size m C) :=
  Common.one_le_mul _ _ hC (pw_one_le (Common.one_le_mul C C hC hC) m)

theorem bounds (E m x : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (accepted E m C x) ⋏ le (accepted E m C x) C := by
  have i := index_bounds x hC
  have a := choose_bounds (norm E m (input m C x)) i.andE₁
  exact .andI a.andE₁ (le_trans a.andE₂ i.andE₂)

theorem prepare (x : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C) :
    let X := element E e m C x
    Γ ⊢[PRAAx] integerRect X m one ⋏ goodClean E m X (accepted E m C x) C :=
  adjust_choice (index C x) alg base ie (RationalDigitColumns.integer m (C*C) (word C x)) hm hC

theorem combine (x y : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C) :
    let B := combined E e m C x y
    Γ ⊢[PRAAx] integerRect B m one ⋏ goodClean E m B (joint E m C x y) C := by
  intro B
  have px := prepare x alg base ie hm hC
  have py := prepare y alg base ie hm hC
  have pos := le_trans Common.one_le_two hC
  exact .andI (integer_product base px.andE₁ py.andE₁)
    (clean_product alg base px.andE₁ py.andE₁ (bounds E m x pos).andE₂
      (bounds E m y pos).andE₂ px.andE₂ py.andE₂)

#print axioms size_pos
#print axioms bounds
#print axioms prepare
#print axioms combine

end LeanProofs.IPRA.Analysis.RationalBoundedInputs

import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisBox
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBoundedProduct
import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelCompletion

/-! # An order computed from an integral multiplication table

The order only uses the multiplication matrices, unit, dimension and
cutoff. Its numerical bounds hold without any field laws. The field
laws and a bound on structure constants ensure closure of the operation. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.Combinatorics.TranslationLabels (order subst_order order_bounds)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalIntegralRepresentation (box_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m C d : PTm n}

def parameters (E e m C : PTm n) := pairT E (pairT e (pairT m C))

def operation : PTm 3 :=
  let data : PTm 3 := var 2
  let dims := sndT (sndT data)
  combineAt (fstT data) (fstT (sndT data)) (fstT dims) (sndT dims) (var 0) (var 1)

def commonOrder (E e m C : PTm n) := order operation (size m C) (parameters E e m C)

ipra_subst parameters [subst_pairT]
ipra_subst commonOrder [subst_order,subst_size,subst_parameters]

theorem operation_at (E e m C x y : PTm n) :
    Γ ⊢[PRAAx] inst3 operation x y (parameters E e m C) ≐ combineAt E e m C x y := by
  ipra_eval! [operation,parameters,subst_combineAt]

theorem common_bounds (E e m : PTm n) (hC : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] le one (commonOrder E e m C) ⋏ le (commonOrder E e m C) (size m C) :=
  order_bounds operation (parameters E e m C) (size_pos m hC)

theorem range (x y : PTm n) (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ie : Γ ⊢[PRAAx] integerRect e m one)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (cap : Γ ⊢[PRAAx] boundedEntries E m m d)
    (small : Γ ⊢[PRAAx] le (pw (m*m*d) m) C) :
    Γ ⊢[PRAAx] lt (combineAt E e m C x y) (size m C) :=
  (combineAt_spec x y field base ie hm hC (box_of_entries _ field.andE₁ base cap small)).andE₁

#print axioms operation_at
#print axioms common_bounds
#print axioms range

end LeanProofs.IPRA.Analysis.RationalBoundedInputs

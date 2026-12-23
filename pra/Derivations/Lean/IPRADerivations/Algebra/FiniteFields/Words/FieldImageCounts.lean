import IPRADerivations.Algebra.FiniteFields.Words.FieldRectangle
import IPRADerivations.Combinatorics.GaussianBinomialTable

/-! # Weighted image counts on a rectangle and its transpose

Use the ordinary kernel on the source side and the kernel in dual
coordinates on the target side. The weights use the other dimension
of the rectangle. Both counts reduce to a single kernel dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle (transpose subst_transpose)
open LeanProofs.IPRA.Combinatorics.GaussianBinomial (weightedCount subst_weightedCount)

variable {k : ℕ} {Γ : List (Fm PTm k)} {p f H : PTm k}

def fieldNullity (p f H n h A : PTm k) :=
  kernelDimension p f H (f*(n+h)) (f*n) (fieldRectangle p f H (n+h) n A) (dualBlocks p f H n)

def sourceImages (p f H z n h A i : PTm k) :=
  pw z ((n+h)*i) * kernelImages p f H (f*(n+h)) (f*n)
    (fieldRectangle p f H (n+h) n A) (dualBlocks p f H n) i

def targetImages (p f H z n h A j : PTm k) :=
  pw z (n*j) * kernelImages p f H (f*n) (f*(n+h))
    (transpose p (f*(n+h)) (f*n) (fieldRectangle p f H (n+h) n A)) (companionBlocks p f H (n+h)) j

ipra_subst fieldNullity [subst_kernelDimension,subst_fieldRectangle,subst_dualBlocks]
ipra_subst sourceImages [subst_kernelImages,subst_fieldRectangle,subst_dualBlocks]
ipra_subst targetImages [subst_kernelImages,subst_fieldRectangle,subst_transpose,subst_companionBlocks]

theorem target_count (z n h A j : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] targetImages p f H z n h A j ≐
      weightedCount (pw p f) z n (fieldNullity p f H n h A + h) j :=
  congrMul (.eqRefl _) (fieldRectangle_images n h j A hf).andE₂.andE₂.andE₂

theorem source_count (z n h A i : PTm k) (hf : Γ ⊢[PRAAx] valid p f H) :
    Γ ⊢[PRAAx] sourceImages p f H z n h A i ≐
      weightedCount (pw p f) z (n+h) (monus (fieldNullity p f H n h A + h) h) i := by
  ipra_rw [Common.monus_of_eq (add_comm (fieldNullity p f H n h A) h)] using [subst_weightedCount]
  exact congrMul (.eqRefl _) (fieldRectangle_images n h i A hf).andE₂.andE₂.andE₁

#print axioms target_count
#print axioms source_count

end LeanProofs.IPRA.Algebra.FiniteFields

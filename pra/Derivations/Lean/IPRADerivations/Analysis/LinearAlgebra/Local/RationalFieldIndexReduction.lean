import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepresentationTransfer
import IPRADerivations.DiophantineNumberTheory.CoprimeFactor

/-! # A bounded index from a field element with prescribed norm factors

The element β and the integral multiplication table determine both
output columns. The only size estimate needed here concerns the
regular representation on the integer box of the indicated radius.
No field inverse or search for an ideal representative enters the
definition of the new index. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good good_of_split)
open LeanProofs.IPRA.Foundations.IntegerRoot (root)
open Products (fact)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalEmbeddedLength (entries subst_entries)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integer_regular integerRect subst_integerRect)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul)
open RationalShortMultiple (vector coefficient reduce_index)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep subst_regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e m β X r C t u : PTm n}

def norm (E m X : PTm n) := weight (regRep E m X) m

def box (E m C r : PTm n) :=
  Fm.all (integerRect (var 0) (Syn.shift m) one ⟶
    entries (var 0) (Syn.shift m) one (Syn.shift r) ⟶
    le (norm (Syn.shift E) (Syn.shift m) (var 0)) (Syn.shift (C*pw r m)))

ipra_subst norm [subst_weight,subst_regRep]
ipra_subst box [subst_integerRect,subst_entries,subst_norm,pw,subst_ap2]

theorem bound_of_box (h : Γ ⊢[PRAAx] box E m C r)
    (ix : Γ ⊢[PRAAx] integerRect X m one) (small : Γ ⊢[PRAAx] entries X m one r) :
    Γ ⊢[PRAAx] le (norm E m X) (C*pw r m) := by
  ipra_elim h at X with [ix,small] using [box,subst_integerRect,subst_entries,subst_norm]

theorem reduce (field : Γ ⊢[PRAAx] isRatField E e m)
    (base : Γ ⊢[PRAAx] integerBasis E m) (ib : Γ ⊢[PRAAx] integerRect β m one)
    (hm : Γ ⊢[PRAAx] le one m) (ht : Γ ⊢[PRAAx] le one t) (hu : Γ ⊢[PRAAx] le one u)
    (det : Γ ⊢[PRAAx] norm E m β ≐ t*u) (cop : Γ ⊢[PRAAx] gcd t u ≐ one)
    (clean : Γ ⊢[PRAAx] gcd u (fact C) ≐ one)
    (cap : Γ ⊢[PRAAx] box E m C (root t m)) :
    let L := regRep E m β
    let A := vector L m t
    let B := coefficient L m t
    let s := quo (norm E m A) t
    Γ ⊢[PRAAx] integerRect A m one ⋏ integerRect B m one ⋏
      matEq (matMul L B m m one) (scaleMat (natCode u) A m one) m one ⋏
      le s C ⋏ norm E m A ≐ t*s ⋏ norm E m B ≐ s*pw u (pred m) ⋏ good s (norm E m B) := by
  intro L A B s
  have il := integer_regular base ib
  have sol := RationalShortMultiple.solution il hm ht hu det cop
  ipra_rcases sol as ⟨ia,nz,small,_,iy,rel⟩
  have map := lift_relation field.andE₁.andE₁ rel
  have h := reduce_index il (integer_regular base ia) (integer_regular base iy) ht hu hm det cop
    clean map (norm_nonzero field nz) (bound_of_box cap ia small)
  ipra_rcases h as ⟨hs,leC,a,b,primeTo⟩
  exact ipra_and [ia,iy,rel,leC,a,b,good_of_split hs (pw_one_le hu _) b primeTo]

#print axioms bound_of_box
#print axioms reduce

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

import IPRADerivations.Algebra.QuadraticRows
import IPRADerivations.DiophantineNumberTheory.BiquadraticNegativeNorm

/-! # Local coefficients of a family of signed norm witnesses

The two row programs read the same prime and external parameter. These
determine both the quadratic order and the precision. The row index
selects the target sign.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (scale)
open WeightedSquaresSeed (subst_sa subst_sb)
open QuadraticNegativeNorm (subst_value)
open OddPrimeNegativeNorm (subst_factor)
open SplitNegativeNorm (subst_imagPart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def constantRe (f : PTm 2) (T p k j x : PTm n) := (signedConstant f T p k j x).re
private def constantIm (f : PTm 2) (T p k j x : PTm n) := (signedConstant f T p k j x).im
private def linearRe (f : PTm 2) (T p k j x : PTm n) := (signedLinear f T p k j x).re
private def linearIm (f : PTm 2) (T p k j x : PTm n) := (signedLinear f T p k j x).im

ipra_subst [constantRe,constantIm,linearRe,linearIm] {s}
  [signedConstant,signedLinear,constantPart,linearPart,choose,scale,QT.add,QT.one,QT.zero,
   QT.ofInt,eisenstein,SplitNegativeNorm.unit,QuadraticNegativeNorm.unit,
   QuadraticNegativeNorm.element,ZT.subst_add,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,
   ZT.subst_natLit,subst_imagPart,subst_sa,subst_sb,subst_factor,subst_value,subst_inst2,
   subst_eqb,rem,subst_ap2,two,one]

private def constantBody (f t k : PTm 2) : QT 3 :=
  let T := inst2 t (var 1) (var 2)
  let P := inst2 k (var 1) (var 2)
  ⟨constantRe f T (var 1) P (var 0) (var 2),constantIm f T (var 1) P (var 0) (var 2)⟩

private def linearBody (f t k : PTm 2) : QT 3 :=
  let T := inst2 t (var 1) (var 2)
  let P := inst2 k (var 1) (var 2)
  ⟨linearRe f T (var 1) P (var 0) (var 2),linearIm f T (var 1) P (var 0) (var 2)⟩

def constants (f t k : PTm 2) : QBody := QBody.bundle (constantBody f t k)

def linears (f t k : PTm 2) : QBody := QBody.bundle (linearBody f t k)

theorem constants_at (f t k : PTm 2) (T P p j x : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t p x ≐ T) (hk : Γ ⊢[PRAAx] inst2 k p x ≐ P) :
    Γ ⊢[PRAAx] QT.eqFm ((constants f t k).val j (pairT p x)) (signedConstant f T p P j x) := by
  have e := QBody.bundle_at (Γ := Γ) (constantBody f t k) j ![p,x]
  simp only [constantBody,subst_constantRe,subst_constantIm,subst_inst2] at e
  change Γ ⊢[PRAAx] QT.eqFm ((constants f t k).val j (pairT p x))
    ⟨constantRe f T p P j x,constantIm f T p P j x⟩
  simp only [QT.eqFm]
  ipra_rw [← ht,← hk] using [QBody.val,ZB.subst_val,subst_pairT,ZT.subst_eq,subst_constantRe,subst_constantIm]
  exact e

theorem linears_at (f t k : PTm 2) (T P p j x : PTm n)
    (ht : Γ ⊢[PRAAx] inst2 t p x ≐ T) (hk : Γ ⊢[PRAAx] inst2 k p x ≐ P) :
    Γ ⊢[PRAAx] QT.eqFm ((linears f t k).val j (pairT p x)) (signedLinear f T p P j x) := by
  have e := QBody.bundle_at (Γ := Γ) (linearBody f t k) j ![p,x]
  simp only [linearBody,subst_linearRe,subst_linearIm,subst_inst2] at e
  change Γ ⊢[PRAAx] QT.eqFm ((linears f t k).val j (pairT p x))
    ⟨linearRe f T p P j x,linearIm f T p P j x⟩
  simp only [QT.eqFm]
  ipra_rw [← ht,← hk] using [QBody.val,ZB.subst_val,subst_pairT,ZT.subst_eq,subst_linearRe,subst_linearIm]
  exact e

#print axioms constants_at
#print axioms linears_at

end LeanProofs.IPRA.DiophantineNumberTheory.BiquadraticNegativeNorm

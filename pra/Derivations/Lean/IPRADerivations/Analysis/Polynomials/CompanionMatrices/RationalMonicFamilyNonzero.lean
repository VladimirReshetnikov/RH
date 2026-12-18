import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyProduct
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicNonzero
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues

/-! # Nonvanishing of a monic comparison from its factors -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalMonicConstant (constant)
open RationalMonicDomain (domain subst_domain)
open RationalMonicNonzero (live subst_live)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (nonzero subst_nonzero congr_value value_multiply value_power)
open RationalProductValues (regular value_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F A c m N x : PTm n} {f : PTm 2}

theorem nonzero_norm (F A m : PTm n) (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (field : Γ ⊢[PRAAx] domain F m) (nz : Γ ⊢[PRAAx] neg (RationalMonicKernel.zeroAt A m)) :
    Γ ⊢[PRAAx] nonzero (norm F A m) :=
  RationalDeterminantAction.det_nonzero (A := multiplicationMatrix F A m) (m := m)
    (RationalMonicDomain.full _ _ _ hm len hf ha field nz)

def liveFactors (f : PTm 2) (m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ live (inst2 f (var 0) (Syn.shift x)) (Syn.shift m))

ipra_subst liveFactors [Syn.shift_subst,Syn.subst_shift,subst_live,subst_inst2]

theorem regular_of_live (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (field : Γ ⊢[PRAAx] domain F m)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (nz : Γ ⊢[PRAAx] liveFactors f m N x) :
    Γ ⊢[PRAAx] regular (norms f) N (arg F m x) := by
  unfold regular
  ipra_enter [hi] with [hm,len,hf,field] using [subst_length,subst_rowShape,subst_domain,subst_arg]
  ipra_rw [norms_at] using [subst_nonzero]
  exact nonzero_norm _ _ _ hm len hf (hs.allOpen.wk.impE hi) field (nz.allOpen.wk.impE hi)

theorem nonzero_constant (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hc : Γ ⊢[PRAAx] nonzero c) :
    Γ ⊢[PRAAx] nonzero (norm F (constant c m) m) :=
  (congr_value _ _ _ hp (value_power _ _ m hp hc).andE₁
    (RationalMonicConstant.scalar _ _ _ hm hf)).andE₁

theorem nonzero_comparison (t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (ha : Γ ⊢[PRAAx] rowShape A m zero)
    (hs : Γ ⊢[PRAAx] shapes f m N x) (hn : Γ ⊢[PRAAx] nonzero (norm F A m))
    (reg : Γ ⊢[PRAAx] regular (norms f) N (arg F m x)) :
    Γ ⊢[PRAAx] nonzero (norm F (comparison f F A m N x t) m) := by
  have h := value_power _ _ t hp (value_product hp reg).andE₁
  exact (congr_value _ _ _ hp (value_multiply _ _ _ hp hn h.andE₁).andE₁
    (norm_comparison t hm len hf ha hs)).andE₁

#print axioms nonzero_norm
#print axioms regular_of_live
#print axioms nonzero_constant
#print axioms nonzero_comparison

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

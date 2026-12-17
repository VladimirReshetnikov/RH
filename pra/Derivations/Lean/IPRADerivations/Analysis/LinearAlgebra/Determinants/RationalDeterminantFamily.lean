import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductBounds

/-! # The product of determinants of a list of square matrices

All hypotheses are pointwise on the original matrices. The two
families need only pair integrally at the prime being tested. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.RationalDeterminantFamily

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalMetric (bounded subst_bounded)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantAction (det_nonzero det_bound det_product_integral)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalEmbeddedLength (entries subst_entries)
open RationalFullRankSolver (fullColumns subst_fullColumns)
open RationalGaussianEmbedding (embed subst_embed)
open RationalMatrixAlgebra (matMul subst_matMul integralRect subst_integralRect)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalProductBounds (nonzero_product product_bound integral_pair)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 2 :=
  determinant (entry (fstT (var 1)) (var 0)) (sndT (var 1))

private theorem body_at (X m i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT X m) ≐ determinant (entry X i) m := by
  ipra_eval [body,subst_determinant,subst_entry]

def weight (X m N : PTm n) := product body N (pairT X m)

def regular (X m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    fullColumns (entry (Syn.shift X) (var 0)) (Syn.shift m) (Syn.shift m))

def boundedEntries (X m N J : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    entries (entry (Syn.shift X) (var 0)) (Syn.shift m) (Syn.shift m) (Syn.shift J))

def paired (p C X m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    integralRect (Syn.shift p) (matMul (entry (Syn.shift C) (var 0)) (entry (Syn.shift X) (var 0))
      (Syn.shift m) (Syn.shift m) (Syn.shift m)) (Syn.shift m) (Syn.shift m))

ipra_subst weight [subst_product]
ipra_subst regular [Syn.shift_subst,Syn.subst_shift,subst_fullColumns,subst_entry]
ipra_subst boundedEntries [Syn.shift_subst,Syn.subst_shift,subst_entries,subst_entry]
ipra_subst paired [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_matMul,subst_entry]

variable {X C m N J p i : PTm n}

theorem regular_at (h : Γ ⊢[PRAAx] regular X m N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] fullColumns (entry X i) m m := by
  ipra_elim h at i with [hi] using [regular,subst_fullColumns,subst_entry]

theorem bounded_at (h : Γ ⊢[PRAAx] boundedEntries X m N J) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entries (entry X i) m m J := by
  ipra_elim h at i with [hi] using [boundedEntries,subst_entries,subst_entry]

theorem paired_at (h : Γ ⊢[PRAAx] paired p C X m N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integralRect p (matMul (entry C i) (entry X i) m m m) m m := by
  ipra_elim h at i with [hi] using [paired,subst_integralRect,subst_matMul,subst_entry]

theorem weight_nonzero (h : Γ ⊢[PRAAx] regular X m N) :
    Γ ⊢[PRAAx] nonzero (weight X m N) := by
  apply nonzero_product
  ipra_enter [hi] with [h] using [subst_regular,subst_nonzero,subst_inst2]
  ipra_scope i sh Δ shifting [X,m]
  ipra_rw [body_at X' m' i] using [subst_nonzero]
  exact det_nonzero (regular_at h hi)

theorem weight_bound (h : Γ ⊢[PRAAx] boundedEntries X m N J) :
    Γ ⊢[PRAAx] bounded (embed (weight X m N)) (pw (pw (m * J) m) N) one := by
  apply product_bound
  ipra_enter [hi] with [h] using [subst_boundedEntries,subst_bounded,subst_embed,subst_inst2]
  ipra_scope i sh Δ shifting [X,m]
  ipra_rw [body_at X' m' i] using [subst_bounded,subst_embed]
  exact det_bound (le_refl _) (bounded_at h hi)

theorem weight_integral (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] paired p C X m N) :
    Γ ⊢[PRAAx] integral p (multiply (weight C m N) (weight X m N)) := by
  refine integral_pair body p N _ _ hp ?_
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_paired,subst_integral,subst_multiply,subst_inst2]
  ipra_scope i sh Δ shifting [C,X,m]
  ipra_rw [body_at C' m' i,body_at X' m' i] using [subst_integral,subst_multiply]
  exact det_product_integral hp (paired_at h hi)

#print axioms weight_nonzero
#print axioms weight_bound
#print axioms weight_integral

end LeanProofs.IPRA.Analysis.RationalDeterminantFamily

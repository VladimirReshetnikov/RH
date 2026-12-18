import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicShiftDivisor
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyNonzero
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTorsionSlots

/-! # Common auxiliary root for a family of local divisibility tests

The slots may use different powers of the same auxiliary root.
Their quotient tests use the original exponents 2e and i. The
precision 2^ℓ enters only in the size test for the chosen power.
Only the ℓ-part of j affects that test.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open Valuation (val)
open RationalCyclicAction (subst_divisor)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalGaussianEmbedding (scalarOne)
open RationalMonicCyclicAction (isOne primitiveAt subst_primitiveAt rootShift shiftedQuotient
  divisor_of_radius)
open RationalMonicLattice (lattice)
open RationalMonicDomain (domain subst_domain)
open RationalMonicFamilyProduct (norms arg subst_arg norms_at nonzero_norm shapes liveFactors)
open RationalMonicIteration (iterate)
open RationalMonicNonzero (live)
open RationalMonicScalarNorm (norm)
open RationalScalarRows (rows subst_rows shaped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p F m T W R x i e h j : PTm n}

def shiftData (ℓ q p F m T W R i e h j : PTm n) :=
  let G := rows T m
  le one i ⋏ le e two ⋏ neg (isOne G m) ⋏
  (isOne (iterate F G m scalarOne (pred q)) m ⋎ isOne (iterate F G m scalarOne (pred p)) m) ⋏
  le one j ⋏ le (pw two ℓ*pw ℓ (val ℓ j)) (pred ℓ*pw ℓ h) ⋏
  lattice ℓ F (shiftedQuotient F G R (rootShift F (rows W m) m j) m i e) m

theorem torsion_of_shift (hl : Γ ⊢[PRAAx] prime ℓ) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (field : Γ ⊢[PRAAx] domain F m)
    (hr : Γ ⊢[PRAAx] rowShape R m zero) (nz : Γ ⊢[PRAAx] live R m)
    (eq : Γ ⊢[PRAAx] x ≐ norm F R m)
    (root : Γ ⊢[PRAAx] primitiveAt ℓ F (rows W m) m h)
    (data : Γ ⊢[PRAAx] shiftData ℓ q p F m T W R i e h j) :
    Γ ⊢[PRAAx] torsionData ℓ q p F m T x i e := by
  dsimp only [shiftData] at data
  ipra_rcases data as ⟨hi,he,ne,period,hj,level,test⟩
  dsimp only [torsionData]
  refine .andI hi (.andI he (.andI ne (.andI period ?_)))
  ipra_rw [eq] using [subst_integral,subst_divisor]
  exact divisor_of_radius hl hm len hf (shaped T m) hr (shaped W m) field ne
    (nonzero_norm F R m hm len hf hr field nz) root (pw_one_le Common.one_le_two ℓ) hj level test

section Family

variable {Δ : List (Fm PTm 2)} {f a d B t k w W h j : PTm 2} {u v D N : PTm 1}

def shiftTests (f a d B t k w W h j : PTm 2) (u v D N : PTm 1) :=
  let r : PTm 3 := var 0
  let ℓ : PTm 3 := var 1
  let key := pairT ℓ (var 2)
  let m := d*Syn.shift D
  primitiveAt (var 0) B (rows W m) m h ⋏
  Fm.all (lt r (Syn.shift (Syn.shift N)) ⟶
    shiftData ℓ (Syn.shift (Syn.shift u)) (Syn.shift (Syn.shift v)) (Syn.shift B)
      (Syn.shift m) (inst2 t r key) (Syn.shift W) (inst2 f r (Syn.shift a))
      (inst2 w r key) (inst2 k r key) (Syn.shift h) (inst2 j r key))

theorem torsion_tests_of_shifts (hl : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one (d*Syn.shift D))
    (len : Δ ⊢[PRAAx] length B ≐ d*Syn.shift D) (hf : Δ ⊢[PRAAx] rowShape B (d*Syn.shift D) zero)
    (field : Δ ⊢[PRAAx] domain B (d*Syn.shift D))
    (hs : Δ ⊢[PRAAx] shapes f (d*Syn.shift D) (Syn.shift N) a)
    (nz : Δ ⊢[PRAAx] liveFactors f (d*Syn.shift D) (Syn.shift N) a)
    (test : Δ ⊢[PRAAx] shiftTests f a d B t k w W h j u v D N) :
    Δ ⊢[PRAAx] torsionTests (norms f) (arg B (d*Syn.shift D) a) d B t k w u v D N := by
  have root := test.andE₁
  dsimp only [torsionTests]
  ipra_enter [hr] with [hl,hm,len,hf,field,root] using
    [Fermat.subst_prime,subst_length,subst_rowShape,subst_domain,subst_arg,subst_primitiveAt,subst_rows]
  ipra_scope r sh Ω shifting [B,d,a]
  have eq := norms_at (Γ := Ω) f r B' (d'*sh (Syn.shift D)) a'
  have shape := hs.allOpen.wk.impE hr
  have live := nz.allOpen.wk.impE hr
  have slot := test.andE₂.allOpen.wk.impE hr
  simp only [Syn.shift,PTm.subst_mul] at shape live slot
  exact torsion_of_shift hl hm len hf field shape live eq root slot

end Family

#print axioms torsion_of_shift
#print axioms torsion_tests_of_shifts

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram

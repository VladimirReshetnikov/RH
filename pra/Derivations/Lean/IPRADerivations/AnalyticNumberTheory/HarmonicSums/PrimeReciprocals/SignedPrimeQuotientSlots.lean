import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCyclicDivisor
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyNonzero
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeTorsionSlots

/-! # Local slot tests in the polynomial presentation

Use the actual polynomial factor for each slot and the coefficients
of the chosen root of unity. The divisibility test is integrality of
one computed polynomial quotient before taking any norms.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralBuffers (coefficients)
open RationalMonicCyclicAction (isOne free_of_residue dividend factorPower divisor_of_quotient)
open RationalMonicDivisibility (quotient)
open RationalMonicDomain (domain subst_domain)
open RationalMonicFamilyProduct (norms arg subst_arg norms_at nonzero_norm shapes liveFactors)
open RationalMonicIteration (iterate)
open RationalMonicNonzero (live)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarRows (rows shaped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p F m T R x i e : PTm n}

def quotientData (ℓ q p F m T R i e : PTm n) :=
  let G := rows T m
  let L := pw two ℓ
  le one i ⋏ le e two ⋏ coefficients ℓ T m ⋏ neg (isOne G m) ⋏
  (isOne (iterate F G m scalarOne (pred q)) m ⋎ isOne (iterate F G m scalarOne (pred p)) m) ⋏
  RationalIntegralCompanion.rows ℓ (quotient F (dividend ℓ F G m L e) (factorPower ℓ F R m L i) m) m

theorem torsion_of_quotient (hl : Γ ⊢[PRAAx] prime ℓ) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (field : Γ ⊢[PRAAx] domain F m) (int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows ℓ F m)
    (hr : Γ ⊢[PRAAx] rowShape R m zero) (nz : Γ ⊢[PRAAx] live R m)
    (eq : Γ ⊢[PRAAx] x ≐ norm F R m)
    (h : Γ ⊢[PRAAx] quotientData ℓ q p F m T R i e) :
    Γ ⊢[PRAAx] torsionData ℓ q p F m T x i e := by
  dsimp only [quotientData] at h
  ipra_rcases h as ⟨hi,he,g,ne,period,test⟩
  have hg := shaped (Γ := Γ) T m
  have free := free_of_residue hm len hf hg field ne
  have hx : Γ ⊢[PRAAx] nonzero x := by
    ipra_rw [eq] using [subst_nonzero]
    exact nonzero_norm F R m hm len hf hr field nz
  have div := divisor_of_quotient (T := pw two ℓ) (e := e) (i := i)
    hl hm len hf hg hr free hx (rationalEq_of_eq eq.eqSymm) int test
  exact .andI hi (.andI he (.andI g (.andI ne (.andI period div))))

section Family

variable {Δ : List (Fm PTm 2)} {f a d B t k w : PTm 2} {u v D N : PTm 1}

def quotientTests (f a d B t k w : PTm 2) (u v D N : PTm 1) :=
  let j : PTm 3 := var 0
  let ℓ : PTm 3 := var 1
  let key := pairT ℓ (var 2)
  Fm.all (lt j (Syn.shift (Syn.shift N)) ⟶
    quotientData ℓ (Syn.shift (Syn.shift u)) (Syn.shift (Syn.shift v)) (Syn.shift B)
      (Syn.shift d*Syn.shift (Syn.shift D)) (inst2 t j key)
      (inst2 f j (Syn.shift a)) (inst2 w j key) (inst2 k j key))

theorem torsion_tests_of_quotients (hl : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one (d*Syn.shift D))
    (len : Δ ⊢[PRAAx] length B ≐ d*Syn.shift D) (hf : Δ ⊢[PRAAx] rowShape B (d*Syn.shift D) zero)
    (field : Δ ⊢[PRAAx] domain B (d*Syn.shift D))
    (int : Δ ⊢[PRAAx] RationalIntegralCompanion.rows (var 0) B (d*Syn.shift D))
    (hs : Δ ⊢[PRAAx] shapes f (d*Syn.shift D) (Syn.shift N) a)
    (nz : Δ ⊢[PRAAx] liveFactors f (d*Syn.shift D) (Syn.shift N) a)
    (h : Δ ⊢[PRAAx] quotientTests f a d B t k w u v D N) :
    Δ ⊢[PRAAx] torsionTests (norms f) (arg B (d*Syn.shift D) a) d B t k w u v D N := by
  dsimp only [torsionTests]
  ipra_enter [hj] with [hl,hm,len,hf,field,int] using
    [Fermat.subst_prime,subst_length,subst_rowShape,subst_domain,RationalIntegralCompanion.subst_rows,
      subst_arg]
  ipra_scope j sh Ω shifting [B,d,a]
  have eq := norms_at (Γ := Ω) f j B' (d'*sh (Syn.shift D)) a'
  have shape := hs.allOpen.wk.impE hj
  have live := nz.allOpen.wk.impE hj
  simp only [Syn.shift,PTm.subst_mul] at shape live
  exact torsion_of_quotient hl hm len hf field int shape live eq (h.allOpen.wk.impE hj)

end Family

#print axioms torsion_of_quotient
#print axioms torsion_tests_of_quotients

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight.CyclicProgram

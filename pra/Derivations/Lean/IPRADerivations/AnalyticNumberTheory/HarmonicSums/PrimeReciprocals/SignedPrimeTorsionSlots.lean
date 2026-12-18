import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicTorsion
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicSlots

/-! # Torsion coefficients for the two local cyclic choices

At each slot use multiplication by a nontrivial root of unity in
the common monic quotient. Its period and nontriviality are tested
on coefficient lists. There is no further matrix input.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open RationalCyclicAction (divisor subst_divisor subst_difference subst_power)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralBuffers (coefficients)
open RationalMatrixAlgebra (subst_matEq subst_identityMat subst_integralRect)
open RationalMonicCyclicAction (isOne period_of_residue free_of_residue)
open RationalMonicDomain (domain subst_domain)
open RationalMonicIteration (iterate)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalScalarRows (rows subst_rows shaped)

ipra_subst cyclicData [subst_divisor,subst_difference,subst_power,subst_integral,subst_matEq,
  subst_identityMat,subst_integralRect,RationalPrimeValuation.subst_nonzero,
  RationalScalarDeterminantGaussianEmbedding.subst_determinant]

namespace CyclicProgram

open private at_prime from
  IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicSlots

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ q p F m T x i e : PTm n}

def torsionData (ℓ q p F m T x i e : PTm n) :=
  let G := rows T m
  le one i ⋏ le e two ⋏ coefficients ℓ T m ⋏ neg (isOne G m) ⋏
  (isOne (iterate F G m scalarOne (pred q)) m ⋎ isOne (iterate F G m scalarOne (pred p)) m) ⋏
  integral ℓ (divisor ℓ (multiplicationMatrix F G m) m x (pw two ℓ) e i)

theorem cyclic_of_torsion (hl : Γ ⊢[PRAAx] prime ℓ) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (field : Γ ⊢[PRAAx] domain F m) (int : Γ ⊢[PRAAx] RationalIntegralCompanion.rows ℓ F m)
    (h : Γ ⊢[PRAAx] torsionData ℓ q p F m T x i e) :
    Γ ⊢[PRAAx] cyclicData ℓ q p m (multiplicationMatrix F (rows T m) m) x i e := by
  dsimp only [torsionData] at h
  ipra_rcases h as ⟨hi,he,g,nz,period,cost⟩
  have hg := shaped (Γ := Γ) T m
  have a := RationalMonicCyclicAction.integral hl hm hf hg int (RationalMonicBasisTest.field _ _ _ g)
  have b := free_of_residue hm len hf hg field nz
  refine .andI hi (.andI he (.andI a (.andI b (.andI ?_ cost))))
  ipra_cases period as [hq,hp] with [hm,len,hf,hg]
  · exact .orI₁ (period_of_residue hm len hf hg hq)
  · exact .orI₂ (period_of_residue hm len hf hg hp)

def torsionOperator (F m T : PTm 2) :=
  multiplicationMatrix (parameter F) (rows T (parameter m)) (parameter m)

theorem torsionOperator_at (F m T : PTm 2) (j ℓ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (torsionOperator F m T) j (pairT ℓ z) ≐
      multiplicationMatrix (inst2 F ℓ z) (rows (inst2 T j (pairT ℓ z)) (inst2 m ℓ z)) (inst2 m ℓ z) := by
  ipra_congr (multiplicationMatrix (var 0) (rows (var 1) (var 2)) (var 2) : PTm 3)
    with [parameter_at F j ℓ z,.eqRefl (inst2 T j (pairT ℓ z)),parameter_at m j ℓ z]
    using [inst2,torsionOperator,subst_multiplicationMatrix,subst_rows]

private theorem convert {V U : PTm n} (eq : Γ ⊢[PRAAx] V ≐ U)
    (h : Γ ⊢[PRAAx] cyclicData ℓ q p m U x i e) :
    Γ ⊢[PRAAx] cyclicData ℓ q p m V x i e := by
  ipra_rw [eq] using [subst_cyclicData]
  exact h

section Family

variable {Δ : List (Fm PTm 2)} {f a d B t k w : PTm 2} {u v D N : PTm 1}

def torsionTests (f a d B t k w : PTm 2) (u v D N : PTm 1) :=
  let j : PTm 3 := var 0
  let ℓ : PTm 3 := var 1
  let key := pairT ℓ (var 2)
  Fm.all (lt j (Syn.shift (Syn.shift N)) ⟶
    torsionData ℓ (Syn.shift (Syn.shift u)) (Syn.shift (Syn.shift v)) (Syn.shift B)
      (Syn.shift d*Syn.shift (Syn.shift D)) (inst2 t j key)
      (inst2 f j (Syn.shift a)) (inst2 w j key) (inst2 k j key))

theorem tests_of_torsion (hl : Δ ⊢[PRAAx] prime (var 0))
    (hm : Δ ⊢[PRAAx] le one (d*Syn.shift D))
    (len : Δ ⊢[PRAAx] length B ≐ d*Syn.shift D) (hf : Δ ⊢[PRAAx] rowShape B (d*Syn.shift D) zero)
    (field : Δ ⊢[PRAAx] domain B (d*Syn.shift D))
    (int : Δ ⊢[PRAAx] RationalIntegralCompanion.rows (var 0) B (d*Syn.shift D))
    (h : Δ ⊢[PRAAx] torsionTests f a d B t k w u v D N) :
    Δ ⊢[PRAAx] tests f a d (torsionOperator B (d*Syn.shift D) t) k w u v D N := by
  dsimp only [tests]
  ipra_enter [hj] with [hl,hm,len,hf,field,int] using
    [Fermat.subst_prime,subst_length,subst_rowShape,subst_domain,RationalIntegralCompanion.subst_rows]
  ipra_scope j sh Ω shifting [B]
  have op := torsionOperator_at (Γ := Ω) B (d*Syn.shift D) t (var 0 : PTm 3) (var 1) (var 2)
  rw [at_prime,at_prime] at op
  simp only [Syn.shift,PTm.subst_mul] at op
  have t := cyclic_of_torsion hl hm len hf field int (h.allOpen.wk.impE hj)
  exact convert op t

end Family

#print axioms cyclic_of_torsion
#print axioms torsionOperator_at
#print axioms tests_of_torsion

end CyclicProgram
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

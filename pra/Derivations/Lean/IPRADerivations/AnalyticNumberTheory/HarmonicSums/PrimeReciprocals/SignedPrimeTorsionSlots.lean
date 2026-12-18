import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicConjugation
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicTorsion
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeCyclicSlots

/-! # Torsion coefficients for the two local cyclic choices

Each slot uses multiplication by a nontrivial root of unity. Its
period gives an integral basis change for this action, even when
the power basis coefficients have denominators at the prime.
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
open RationalCyclicAction (divisor subst_divisor subst_difference subst_power power
  periodOperator subst_periodOperator difference integral_of_two_periods)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixAlgebra (matEq identityMat subst_matEq subst_identityMat subst_integralRect)
open RationalMonicCyclicAction (isOne period_of_residue free_of_residue)
open RationalMonicDomain (domain subst_domain)
open RationalMonicIteration (iterate)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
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
  le one i ⋏ le e two ⋏ neg (isOne G m) ⋏
  (isOne (iterate F G m scalarOne (pred q)) m ⋎ isOne (iterate F G m scalarOne (pred p)) m) ⋏
  integral ℓ (divisor ℓ (multiplicationMatrix F G m) m x (pw two ℓ) e i)

private theorem shift_period {U : PTm n} (hl : Γ ⊢[PRAAx] prime ℓ)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] le one i) (he : Γ ⊢[PRAAx] le e two)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U m) m))
    (period : Γ ⊢[PRAAx] matEq (power U m (pred q)) (identityMat m) m m ⋎
      matEq (power U m (pred p)) (identityMat m) m m)
    (cost : Γ ⊢[PRAAx] integral ℓ (divisor ℓ U m x (pw two ℓ) e i)) :
    Γ ⊢[PRAAx] cyclicData ℓ q p m (periodOperator ℓ U m (pred q*pred p)) x i e := by
  have a := Order.le_of_lt_succ (a := one) (le_congr (.eqRefl two) (Common.pos_of_two_le hq) hq)
  have b := Order.le_of_lt_succ (a := one) (le_congr (.eqRefl two) (Common.pos_of_two_le hp) hp)
  have h := integral_of_two_periods hl a b period
  have eq := h.andE₂.andE₁
  refine .andI hi (.andI he (.andI h.andE₁ (.andI ?_ (.andI h.andE₂.andE₂ ?_))))
  · ipra_rw [eq] using [subst_nonzero]
    exact free
  · dsimp only [divisor]
    ipra_rw [eq] using [subst_integral,RationalDivision.subst_divide,RationalArithmetic.subst_multiply,
      RationalScalarPowerGaussianEmbedding.subst_power]
    exact cost

theorem cyclic_of_torsion (hl : Γ ⊢[PRAAx] prime ℓ) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (field : Γ ⊢[PRAAx] domain F m)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] torsionData ℓ q p F m T x i e) :
    Γ ⊢[PRAAx] cyclicData ℓ q p m
      (periodOperator ℓ (multiplicationMatrix F (rows T m) m) m (pred q*pred p)) x i e := by
  dsimp only [torsionData] at h
  ipra_rcases h as ⟨hi,he,nz,period,cost⟩
  have hg := shaped (Γ := Γ) T m
  have free := free_of_residue hm len hf hg field nz
  refine shift_period hl hq hp hi he free ?_ cost
  ipra_cases period as [a,b] with [hm,len,hf,hg]
  · exact .orI₁ (period_of_residue hm len hf hg a)
  · exact .orI₂ (period_of_residue hm len hf hg b)

def torsionOperator (F m T q p : PTm 2) :=
  let d := parameter m
  periodOperator (fstT (var 1)) (multiplicationMatrix (parameter F) (rows T d) d) d
    (pred (parameter q)*pred (parameter p))

theorem torsionOperator_at (F m T q p : PTm 2) (j ℓ z : PTm n) :
    Γ ⊢[PRAAx] inst2 (torsionOperator F m T q p) j (pairT ℓ z) ≐
      periodOperator ℓ (multiplicationMatrix (inst2 F ℓ z)
        (rows (inst2 T j (pairT ℓ z)) (inst2 m ℓ z)) (inst2 m ℓ z)) (inst2 m ℓ z)
        (pred (inst2 q ℓ z)*pred (inst2 p ℓ z)) := by
  ipra_congr (periodOperator (var 0)
    (multiplicationMatrix (var 1) (rows (var 2) (var 3)) (var 3)) (var 3)
    (pred (var 4)*pred (var 5)) : PTm 6)
    with [fst_pair ℓ z,parameter_at F j ℓ z,.eqRefl (inst2 T j (pairT ℓ z)),parameter_at m j ℓ z,
      parameter_at q j ℓ z,parameter_at p j ℓ z]
    using [inst2,torsionOperator,subst_periodOperator,subst_multiplicationMatrix,subst_rows]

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
    (hu : Δ ⊢[PRAAx] le two (Syn.shift u)) (hv : Δ ⊢[PRAAx] le two (Syn.shift v))
    (h : Δ ⊢[PRAAx] torsionTests f a d B t k w u v D N) :
    Δ ⊢[PRAAx] tests f a d (torsionOperator B (d*Syn.shift D) t (Syn.shift u) (Syn.shift v)) k w u v D N := by
  dsimp only [tests]
  ipra_enter [hj] with [hl,hm,len,hf,field,hu,hv] using
    [Fermat.subst_prime,subst_length,subst_rowShape,subst_domain]
  ipra_scope j sh Ω shifting [B]
  have op := torsionOperator_at (Γ := Ω) B (d*Syn.shift D) t (Syn.shift u) (Syn.shift v) (var 0 : PTm 3) (var 1) (var 2)
  rw [at_prime,at_prime,at_prime,at_prime] at op
  simp only [Syn.shift,PTm.subst_mul] at op
  have t := cyclic_of_torsion hl hm len hf field hu hv (h.allOpen.wk.impE hj)
  exact convert op t

end Family

#print axioms cyclic_of_torsion
#print axioms torsionOperator_at
#print axioms tests_of_torsion

end CyclicProgram
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

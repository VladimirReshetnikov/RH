import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerBasisRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTowerSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceFrobenius

/-! # Split cyclic actions on trace orders

Keep the matrix, the normalizing column and the program for evaluation
together. At conductor one all three matrices are the identity. For the
two nontrivial factor types use the generator of the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect integer_identity integerBasis_at integral_of_integer)
open RationalMatrixAlgebra
open RationalMatrixValuation (primitiveRows trivialRow trivial_rows power_one)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_id stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p m s : PTm n}

structure RowGenerator (n : ℕ) where
  T : PTm n
  X : PTm n
  F : PTm 2
  z : PTm n

structure SplitGenerator (Γ : List (Fm PTm n)) (q M : PTm n) (A : TraceOrder n)
    (G : RowGenerator n) : Prop where
  valid : Γ ⊢[PRAAx] A.valid
  regular : Γ ⊢[PRAAx] inRegAlg A.E A.a A.dim G.T
  integer : Γ ⊢[PRAAx] integerRect G.T A.dim A.dim
  period : Γ ⊢[PRAAx] matEq (power G.T A.dim M) (identityMat A.dim) A.dim A.dim
  column : Γ ⊢[PRAAx] integralRect q G.X A.dim one
  rows : Γ ⊢[PRAAx] primitiveRows G.F q M G.T G.X A.dim G.z

def identityGenerator : RowGenerator n :=
  ⟨identityMat one, identityMat one, trivialRow, zero⟩

def powerGenerator (A : TraceOrder n) : RowGenerator n :=
  ⟨entry A.E one, stdCol A.dim zero, powerRowProgram, A.dim⟩

theorem seed_generator (hq : Γ ⊢[PRAAx] prime q) :
    SplitGenerator Γ q one seed identityGenerator := by
  have v := (Tower.seed (Γ := Γ) q).valid
  exact ⟨v, inRegAlg_id _ _ _ v.andE₂.andE₁.andE₁.andE₁, integer_identity _,
    power_one _ _, integralRect_identityMat _ _ hq, trivial_rows hq⟩

theorem power_generator {A : TraceOrder n} {M : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (v : Γ ⊢[PRAAx] A.valid) (hh : Γ ⊢[PRAAx] lt one A.dim)
    (period : Γ ⊢[PRAAx] matEq (power (entry A.E one) A.dim M)
      (identityMat A.dim) A.dim A.dim)
    (rows : Γ ⊢[PRAAx] primitiveRows powerRowProgram q M (entry A.E one)
      (stdCol A.dim zero) A.dim A.dim) :
    SplitGenerator Γ q M A (powerGenerator A) :=
  ⟨v, regular_entry v.andE₂.andE₁.andE₁.andE₁ hh, integerBasis_at v.andE₂.andE₂.andE₁ hh,
    period, integral_of_integer hq (RationalNegacyclic.integer_standard v.andE₁), rows⟩

theorem cyclotomic_generator (hq : Γ ⊢[PRAAx] prime q)
    (hm : Γ ⊢[PRAAx] le two m) (hs : Γ ⊢[PRAAx] le one s)
    (size : Γ ⊢[PRAAx] p ≐ succ m) :
    SplitGenerator Γ q (s*succ m) (cyclotomic p m s) (powerGenerator (cyclotomic p m s)) := by
  have hp : Γ ⊢[PRAAx] le two p := by ipra_le! with [hm,size]
  have v := cyclotomic_valid hs hp (size.eqTrans (succ_eq_add_one m))
  have hh := degree_bound hm hs
  exact power_generator hq v hh (cyclotomic_period hs (mul_comm m s) hh)
    (cyclotomic_rows hq hs (mul_comm m s) hh)

theorem binary_generator (e : PTm n) (hq : Γ ⊢[PRAAx] prime q) :
    SplitGenerator Γ q (pw two (succ e)*two) (binary e) (powerGenerator (binary e)) := by
  have pos := degree_bound (Γ := Γ) (le_refl two) (pw_one_le Common.one_le_two e)
  have hh := lt_congr (.eqRefl _) ((mul_comm two (pw two e)).eqTrans (pw_succ two e).eqSymm) pos
  exact power_generator hq (binary_marked e).andE₁ hh (binary_period hh) (binary_rows hq hh)

#print axioms seed_generator
#print axioms power_generator
#print axioms cyclotomic_generator
#print axioms binary_generator

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

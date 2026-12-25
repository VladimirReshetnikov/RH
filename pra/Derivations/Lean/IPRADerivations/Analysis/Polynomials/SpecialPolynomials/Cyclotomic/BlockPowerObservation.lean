import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBlockSampleSum
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.SampledPowerColumn

/-! # A sampled block gives the scaled observation of its polynomial -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalFirstBlock (block)
open RationalFunctionalPairing (sampleSum sample_block_scaled sampleProduct sample_product_sum sample_congr)
open RationalMatrixAlgebra (matMul matEq)
open RationalPowerColumn (ascending)
open RationalStarAlgebraTraceForm (stdCol algMul)
open TerminalVacuumCyclotomicMultiplication (observation)
open TerminalVacuumCyclotomicPowers (observed subst_observed)

variable {m : ℕ} {Γ : List (Fm PTm m)} {n h d s : PTm m}

def scaled (Z : PTm 3) (j x s h c p P a : PTm m) : Fm PTm m :=
  .all (lt (var 0) (Syn.shift h) ⟶
    inst3 Z (Syn.shift s*Syn.shift h+var 0) (Syn.shift j) (Syn.shift x) ≐
      qmul (Syn.shift c) (observed (Syn.shift p) (Syn.shift P) (Syn.shift a) (var 0)))

ipra_subst scaled {k} [subst_inst3,subst_qmul,subst_observed]

theorem block_observation (Z : PTm 3) (G j x c p P a : PTm m)
    (hs : Γ ⊢[PRAAx] lt s n) (dim : Γ ⊢[PRAAx] d ≐ n*h) (hh : Γ ⊢[PRAAx] le one h)
    (values : Γ ⊢[PRAAx] scaled Z j x s h c p P a) :
    Γ ⊢[PRAAx] sampleSum Z d j x (matMul (block n h s) (ascending G h) d h one) ≐
      qmul c (observation G h p P a) := by
  refine (sample_block_scaled Z phase j x (ascending G h) a (pairT p P) c hs dim ?_).eqTrans
    (qmul_congr (.eqRefl _) (observation_sum G p P a hh).eqSymm)
  ipra_enter [hi] using [subst_pairT,subst_inst3,subst_qmul]
  exact (values.allOpen.wk.impE hi).eqTrans
    (qmul_congr (.eqRefl _) (phase_at _ _ _ _).eqSymm)

theorem product_observation {Γ : List (Fm PTm 1)} (Z : PTm 3) (E G j i k c p P a : PTm 1)
    {n h d s : PTm 1} (hs : Γ ⊢[PRAAx] lt s n) (dim : Γ ⊢[PRAAx] d ≐ n*h)
    (hh : Γ ⊢[PRAAx] le one h) (values : Γ ⊢[PRAAx] scaled Z j (var 0) s h c p P a)
    (product : Γ ⊢[PRAAx] matEq (algMul E d (stdCol d i) (stdCol d k))
      (matMul (block n h s) (ascending G h) d h one) d one) :
    Γ ⊢[PRAAx] sampleProduct Z E d j i k ≐ qmul c (observation G h p P a) :=
  (sample_product_sum Z E d j i k).eqTrans ((sample_congr Z j (var 0) product).eqTrans
    (block_observation Z G j (var 0) c p P a hs dim hh values))

#print axioms subst_scaled
#print axioms block_observation
#print axioms product_observation

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

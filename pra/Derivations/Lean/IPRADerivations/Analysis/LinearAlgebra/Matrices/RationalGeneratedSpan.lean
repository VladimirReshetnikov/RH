import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratingKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanGaussian

/-! # A regular span built from the source columns

Generate all translates, select a basis, and take the coordinates
of the original columns in it. A scalar normalization can be applied
after selecting the basis. The unnormalized table is still available
for the local lattice tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open GaussianMatrixEnergy (realified assemble imaginary realified_of_parts assemble_parts)
open RationalGaussianProduct (project)
open RationalRealification (realify_scale)
open RationalDivision (rationalEq_of_eq)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (originSelector coordinates selected_factorization)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalPermutationMatrix (shuffle)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Span n) {m k X W c s : PTm n}

def generated (X m k : PTm n) : Span n :=
  { a with K := generator, m := m, k := k, z := generatorData m a.args X }

def originalColumns :=
  let C := coordinates (identityMat a.rows) a.table a.rows a.cols a.target
  matMul C (originSelector a.k a.N) a.target a.cols a.k

theorem recover :
    Γ ⊢[PRAAx] matEq (matMul a.basis a.originalColumns a.rows a.target a.k)
      (matMul a.table (originSelector a.k a.N) a.rows a.cols a.k) a.rows a.k := by
  have fac := selected_factorization _ a.table a.rows a.cols (sym (Γ := Γ) _) (pivots _)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
    (matMul_congr_left _ _ _ _ fac.andE₂.andE₁)

theorem recover_scaled (X c k : PTm n) (hq : Γ ⊢[PRAAx] le two a.q)
    (hp : Γ ⊢[PRAAx] le two a.p) (hm : Γ ⊢[PRAAx] le one m) :
    let e := a.generated X m k
    let A := scaleMat c e.originalColumns e.target k
    Γ ⊢[PRAAx] matEq (matMul (shuffle e.N m) (matMul e.basis A e.rows e.target k)
      (e.N*m) e.rows k) (scaleMat c X (e.N*m) k) (e.N*m) k := by
  intro e A
  refine matEq_trans (matMul_congr_right _ _ _ _ (scaleMat_mul_left _ _ _ _ _ _)) ?_
  refine matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_of_eq (.eqRefl _)) ?_)
  exact matEq_trans (matMul_congr_right _ _ _ _ e.recover) (read_generator X k a.d a.f hq hp hm)

theorem reads_generated (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (scaled : Γ ⊢[PRAAx] matEq (scaleMat c X (a.N*two) (s*two)) (realified W a.N s)
      (a.N*two) (s*two)) :
    let e := a.generated X two (s*two)
    Γ ⊢[PRAAx] e.reads (scaleMat c e.originalColumns e.target (s*two)) W s :=
  matEq_trans (a.recover_scaled X c (s*two) hq hp Common.one_le_two) scaled

/-- Normalize both rational parts using the same scale as the selected columns. -/
def normalizedSource (c W N s : PTm n) :=
  assemble (scaleMat c (project W N s) N s) (scaleMat c (imaginary W N s) N s) N s

theorem reads_source (c W s : PTm n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p) :
    let e := a.generated (realified W a.N s) two (s*two)
    Γ ⊢[PRAAx] e.reads (scaleMat c e.originalColumns e.target (s*two))
      (normalizedSource c W a.N s) s :=
  a.reads_generated hq hp (matEq_trans (realify_scale _ _ _ _ _)
    (matEq_symm (realified_of_parts (assemble_parts _ _ _ _))))

#print axioms reads_source
#print axioms recover
#print axioms recover_scaled
#print axioms reads_generated

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

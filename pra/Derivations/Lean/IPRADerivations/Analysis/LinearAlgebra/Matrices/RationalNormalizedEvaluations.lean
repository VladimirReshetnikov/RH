import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEvaluationGram

/-! # Local comparison using just the evaluation columns

The local calculation needs no map into an ambient space. It
suffices to produce a table Z for which Q H⁻¹ Z and P B* V agree.
The pairing can then be tested directly on Z in the scaled dual
metric. The scalar correction is the ratio of the multipliers of
P and Q. -/

set_option autoImplicit false
set_option maxHeartbeats 3350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalDivision (divide rationalEq_refl)
open RationalGramPullback (metricGram_pullback)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLiftCompression (adjointImage pairing energy_pairing normalized_similarity)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_comm)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalPrimeValuationOrder (nonzero_divide)
open RationalProjectedEnergy (energy)
open RationalRealification (scalarAction realify scalarNormSq scalar_similarity repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {G H B V m s k Z N N' u v : PTm n}

theorem normalized_dual_pairing (c : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (nz : Γ ⊢[PRAAx] nonzero u) (nz' : Γ ⊢[PRAAx] nonzero v)
    (left : Γ ⊢[PRAAx] matEq (metricGram H N s s) (scaleMat u H s s) s s)
    (right : Γ ⊢[PRAAx] matEq (metricGram H N' s s) (scaleMat v H s s) s s)
    (same : Γ ⊢[PRAAx] matEq (matMul N' (matMul (ratInv H s) Z s s k) s s k)
      (matMul N (adjointImage G H B V m s k) s s k) s k) :
    let U := scaleMat c (energy G H B m s) m m
    let ρ := divide u v
    Γ ⊢[PRAAx] nonzero ρ ⋏ matEq (metricGram (scaleMat c (ratInv H s) s s) Z s k)
      (scaleMat ρ (pairing G V U m k) k k) k k := by
  intro U ρ
  let W := adjointImage G H B V m s k
  have cmp := normalized_similarity hn nz' left right same
  have dual := metricGram_pullback (matEq_refl (matMul (ratInv H s) Z s s k) s k)
    (inverse_gram hs hn)
  have pull := matEq_trans (matEq_symm dual) (matEq_trans
    (metricGram_pullback cmp.andE₁ cmp.andE₂) (metricGram_scale_metric ρ H W s k))
  exact .andI (nonzero_divide nz nz') (ipra_chain matEq_trans with matEq_symm [
    metricGram_scale_metric c (ratInv H s) Z s k,
    scaleMat_congr_matEq (rationalEq_refl c) pull, scaleMat_comm c ρ (metricGram H W s k) k k,
    ← scaleMat_congr_matEq (rationalEq_refl ρ) (energy_pairing c B V k gs hs hn)])

variable {h w E Q S F h' w' Q' F' : PTm 2}
  {a b r d x z P X Y L a' b' x' : PTm n}

theorem twisted_evaluations (c : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m)
    (hs : Γ ⊢[PRAAx] symmetric (realify X Y s s) (s*two))
    (hn : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (nz : Γ ⊢[PRAAx] nonzero (scalarNormSq a b))
    (nz' : Γ ⊢[PRAAx] nonzero (scalarNormSq a' b'))
    (base : Γ ⊢[PRAAx] separated h w E Q F S s m x G V k r d z L a b P)
    (split : Γ ⊢[PRAAx] splitTables h' Q' (repeatRows S) F' (s*two) r d x' z)
    (first : Γ ⊢[PRAAx] matEq (matMul (scalarAction a' b' s) (combine h' w' Q' (s*two) r x')
      (s*two) (s*two) r) P (s*two) r) :
    let t := s*two
    let H := realify X Y s s
    let U := assembly c G H h w E t m x
    let ρ := divide (scalarNormSq a b) (scalarNormSq a' b')
    let Z := evaluations h' w' F' t d k x' L
    Γ ⊢[PRAAx] nonzero ρ ⋏ matEq (metricGram (scaleMat c (ratInv H t) t t) Z t k)
      (scaleMat ρ (pairing G V U m k) k k) k k := by
  intro t H U ρ Z
  have ref := twisted_image hn base.andE₁ base.andE₂.andE₁ base.andE₂.andE₂
  refine normalized_dual_pairing c gs hs hn nz nz' (scalar_similarity a b X Y s)
    (scalar_similarity a' b' X Y s) (matEq_trans ?_ (matEq_symm ref))
  unfold Z evaluations
  ipra_mat_mul [twisted_coefficients hn split first]

#print axioms normalized_dual_pairing
#print axioms twisted_evaluations

end LeanProofs.IPRA.Analysis.RationalRowProducts

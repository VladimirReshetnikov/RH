import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwistedRowSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNormalizedImages

/-! # A proportional pairing from two weighted assemblies

After normalizing the first sums, only the shared table P, the
common right factors S and the source map L enter the image.
The class counts, summands, weights and ambient dimensions of
the two lifts may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 2950000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalDivision (divide)
open RationalFullRankSolver (fullColumns)
open RationalLiftCompression (pairing energy_pairing_of_twists)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy (energy)
open RationalRealification (realify scalarAction scalarNormSq repeatRows)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h w E Q S F h' w' E' Q' F' : PTm 2}
  {a b s r d x z P X Y G V m k L a' b' x' G' V' m' c : PTm n}

def assembly (c G H : PTm n) (h w E : PTm 2) (s m x : PTm n) :=
  scaleMat c (energy G H (synthesis h w E s m x) m s) m m

def separated (h w E Q F S : PTm 2) (s m x G V k r d z L a b P : PTm n) :=
  let t := s*two
  factors h E F t m x (matMul G V m m k) k d L ⋏
  splitTables h Q (repeatRows S) F t r d x z ⋏
  matEq (matMul (scalarAction a b s) (combine h w Q t r x) t t r) P t r

theorem twisted_nonzero
    (gs : Γ ⊢[PRAAx] symmetric G m)
    (hs : Γ ⊢[PRAAx] symmetric (realify X Y s s) (s*two))
    (hp : Γ ⊢[PRAAx] positivePivots (realify X Y s s) (s*two))
    (hc : Γ ⊢[PRAAx] nonzero c)
    (data : Γ ⊢[PRAAx] separated h w E Q F S s m x G V k r d z L a b P)
    (rank : Γ ⊢[PRAAx] fullColumns (matMul (coefficients X Y P S s r d z) L (s*two) d k)
      (s*two) k) :
    let U := assembly c G (realify X Y s s) h w E (s*two) m x
    Γ ⊢[PRAAx] nonzero (determinant (pairing G V U m k) k) :=
  pairing_nonzero data.andE₁
    (twisted_coefficients (symmetric_positive_nonzero _ _ hs hp) data.andE₂.andE₁ data.andE₂.andE₂)
    rank gs hs hp hc

theorem gram_of_weighted_operator (G U V m k : PTm n) :
    Γ ⊢[PRAAx] matEq (metricGram (matMul G U m m m) V m k) (pairing G V U m k) k k := by
  unfold metricGram pairing RationalMetricPairing.pairing
  ipra_mat_mul

theorem twisted_pairing (c : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gs' : Γ ⊢[PRAAx] symmetric G' m')
    (hs : Γ ⊢[PRAAx] symmetric (realify X Y s s) (s*two))
    (hn : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two)))
    (nz : Γ ⊢[PRAAx] nonzero (scalarNormSq a b))
    (nz' : Γ ⊢[PRAAx] nonzero (scalarNormSq a' b'))
    (base : Γ ⊢[PRAAx] separated h w E Q F S s m x G V k r d z L a b P)
    (localData : Γ ⊢[PRAAx] separated h' w' E' Q' F' S s m' x' G' V' k r d z L a' b' P) :
    let H := realify X Y s s
    let U := assembly c G H h w E (s*two) m x
    let U' := assembly c G' H h' w' E' (s*two) m' x'
    let ρ := divide (scalarNormSq a b) (scalarNormSq a' b')
    Γ ⊢[PRAAx] nonzero ρ ⋏ matEq (metricGram (matMul G' U' m' m' m') V' m' k)
      (scaleMat ρ (pairing G V U m k) k k) k k := by
  intro H U U' ρ
  have first := twisted_image hn base.andE₁ base.andE₂.andE₁ base.andE₂.andE₂
  have second := twisted_image hn localData.andE₁ localData.andE₂.andE₁ localData.andE₂.andE₂
  have tr := energy_pairing_of_twists c X Y s a b a' b' gs gs' hs hn nz nz'
    (matEq_trans second (matEq_symm first))
  exact .andI tr.andE₁ (matEq_trans (gram_of_weighted_operator G' U' V' m' k) tr.andE₂)

#print axioms twisted_nonzero
#print axioms gram_of_weighted_operator
#print axioms twisted_pairing

end LeanProofs.IPRA.Analysis.RationalRowProducts

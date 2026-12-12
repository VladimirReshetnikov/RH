import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedRecurrence

/-! Scale the entire initial orbit by the same prime power.
The required exponent is computed on the unscaled orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedClearing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDiagonalDeterminant (diagonal)
open Primes (prime)
open RationalArithmetic (multiply multiply_guard guard_congr)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow)
open RationalGaussianEmbedding (embed embed_multiply embed_congr)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalPrimeValuation (ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedAction (power)
open TerminalIndexedColumn (get)
open TerminalIndexedDenominator (digits enough clear)
open TerminalIndexedMatrix (same sameRow lift mul)
open TerminalIndexedOrbit (vector basis column lookup)
open TerminalIndexedRatio (clock)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def loss (p F G m S a b : PTm n) := digits p (basis p F G m S a b zero) m
ipra_subst loss

theorem ratio_step (p a b v j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qmul (embed (clock p a b zero j)) (embed (ratio p v zero)) ≐
      embed (clock p a b v j) := by
  unfold clock
  refine (embed_multiply _ _).eqSymm.eqTrans
    (embed_congr ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
  ipra_congr (ratio (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl p,show Γ ⊢[PRAAx] j*a+zero*b+zero+v ≐ j*a+zero*b+v by ipra_ring,
      show Γ ⊢[PRAAx] j*b+zero*a+zero+zero ≐ j*b+zero*a+zero by ipra_ring]

theorem scaled (p F G m S a b v i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (lift (basis p F G m S a b v) m) i j ≐
      qmul (embed (ratio p v zero)) (cell (lift (basis p F G m S a b zero) m) i j) := by
  have hm := le_trans (Common.one_le_succ i) hi
  have eq := TerminalIndexedPowers.scaled F G m (clock p a b zero j) (ratio p v zero)
    (clock p a b v j) (j*S) hm len hf (ratio_step p a b v j hp)
  have r := TerminalIndexedScale.right (power F G m (clock p a b zero j) (j*S))
    (embed (ratio p v zero)) m i zero hi hm
  exact (get (column p F G m S a b v j hj) hi).eqTrans
    ((TerminalIndexedMatrix.get eq hi hm).eqSymm.eqTrans (r.eqTrans
      (qmul_congr (.eqRefl _) (get (column p F G m S a b zero j hj) hi).eqSymm)))

theorem agreement (p F G m S a b v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] same (lift (basis p F G m S a b v) m)
      (mul (diagonal (embed (ratio p v zero)) m m) (lift (basis p F G m S a b zero) m) m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hp,len,hf] using [Fermat.subst_prime,subst_length,subst_rowShape]
  ipra_scope [i,j] sh Δ shifting [p,F,G,m,S,a,b,v]
  exact (scaled p' F' G' m' S' a' b' v' i j hp len hf hi hj).eqTrans
    (TerminalIndexedScale.left _ _ _ _ _ hi hj).eqSymm

theorem scale_cell (p F G m S a b v i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (basis p F G m S a b v) i j ≐
      multiply (ratio p v zero) (cell (basis p F G m S a b zero) i j) := by
  let B := basis p F G m S a b v
  let A := basis p F G m S a b zero
  have h := le_trans (le_succ_self one) hp.andE₁
  have ok := TerminalIndexedReadback.canonical F G m (clock p a b v j) (j*S) (slot m i)
    (normalize_well_formed _ _ (pw_one_le h _)) (slot_range m i hi)
  have guard := guard_congr (lookup p F G m S a b v i j hi hj) ok
  have eq := (matrix_lookup B m m i j hi hj).eqSymm.eqTrans (scaled p F G m S a b v i j hp len hf hi hj)
  exact canonical_equal_of_embedding _ _ guard (multiply_guard _ _) (eq.eqTrans
    ((qmul_congr (.eqRefl _) (matrix_lookup A m m i j hi hj)).eqTrans (embed_multiply _ _).eqSymm))

theorem integral (p F G m S a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] integralMatrix p (basis p F G m S a b (loss p F G m S a b)) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,len,hf] using [Fermat.subst_prime,subst_length,subst_rowShape]
  ipra_scope [i,j] sh Δ shifting [p,F,G,m,S,a,b]
  let v := loss p' F' G' m' S' a' b'
  let A := basis p' F' G' m' S' a' b' zero
  exact transfer _ (scale_cell p' F' G' m' S' a' b' v i j hp len hf hi hj)
    (clear _ _ _ hp (enough p' A m' i j hi hj))

#print axioms agreement
#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexedClearing
